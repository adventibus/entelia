"""The recorder of a test server's history (verification.md §8): an HTTP proxy in its own process,
between every client and the server.

For each request it:
- logs the request before forwarding it;
- forwards it on a new connection;
- reads the server's whole answer, even when the client has gone (a Worker killed mid-request
  loses nothing here);
- logs the answer, then passes it on.

A request that could not reach the server is logged as ``not_sent`` and its connection is reset
(the client sees no answer, as it would without the recorder); one whose answer was cut off is
logged as ``lost``. Every answer closes its connection, so a client opens one per request.

The tests post marks to the control port around a server outage:
- ``hold`` before they stop the server: the recorder stops listening, so a client is refused a
  connection exactly as by a stopped server, and every request it logs reached the server;
- ``down`` once the server has stopped;
- ``up`` once it answers again: the recorder listens again.

The recorder is never killed by a test.

Log lines (JSON):
- ``{"id", "t", "send": {"method", "path", "query", "body"}}``;
- then ``{"id", "t", "status", "answer"}`` or ``{"id", "t", "error"}``;
- marks: ``{"t", "mark"}``, ``mark`` one of ``hold``, ``down``, ``up``.

``t`` is in milliseconds of the wall clock, the clock the server's leases use.

Run: ``python recorder.py <port> <control port> <upstream URL> <log>`` (a port of 0: one the system
chooses). Several upstream URLs, comma-separated, are servers of one store (engine.md §10): the
requests go to them in turn, so one client's requests reach different Engines, and the log is one
history of the one logical CEM. Once listening it writes ``<log>.ready``: the two ports bound, ``"<port> <control port>"``.
"""

from __future__ import annotations

import base64
import http.client
import itertools
import json
import os
import signal
import socket
import struct
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qsl, urlsplit



def now_ms() -> float:
    return time.time() * 1000


def parsed(body: bytes):
    if not body:
        return None
    try:
        return json.loads(body)
    except ValueError:
        return {"raw": base64.b64encode(body).decode()}


class Log:
    def __init__(self, path: Path) -> None:
        self.file = open(path, "a", buffering=1)
        self.lock = threading.Lock()
        self.ids = itertools.count()

    def write(self, entry: dict) -> None:
        with self.lock:
            self.file.write(json.dumps(entry) + "\n")
            self.file.flush()


def handler(upstream: str, log: Log):
    targets = itertools.cycle([urlsplit(u) for u in upstream.split(",")])
    turn = threading.Lock()

    class Forward(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *args) -> None:  # quiet
            pass

        def handle_one(self, method: str) -> None:
            length = int(self.headers.get("Content-Length") or 0)
            body = self.rfile.read(length) if length else b""
            if len(body) < length:  # the client went away before its request was whole
                self.close_connection = True  # nothing of it is forwarded, as no server would act on it
                return
            url = urlsplit(self.path)
            self.close_connection = True
            id = next(log.ids)
            log.write({"id": id, "t": now_ms(), "send": {
                "method": method, "path": url.path, "query": dict(parse_qsl(url.query)), "body": parsed(body)}})
            headers = {k: v for k, v in self.headers.items() if k.lower() not in ("host", "connection", "keep-alive")}
            with turn:
                target = next(targets)
            conn = http.client.HTTPConnection(target.hostname or "", target.port, timeout=600)
            try:
                try:
                    conn.connect()
                except OSError as e:
                    log.write({"id": id, "t": now_ms(), "error": "not_sent", "detail": str(e)})
                    self.reset()
                    return
                try:
                    conn.request(method, self.path, body=body, headers=headers)
                    response = conn.getresponse()
                    answer = response.read()
                except (OSError, http.client.HTTPException) as e:
                    log.write({"id": id, "t": now_ms(), "error": "lost", "detail": str(e)})
                    self.reset()
                    return
            finally:
                conn.close()
            log.write({"id": id, "t": now_ms(), "status": response.status, "answer": parsed(answer)})
            passed = {k: v for k, v in response.getheaders()
                      if k.lower() not in ("content-length", "connection", "transfer-encoding", "keep-alive")}
            self.reply(response.status, answer, passed)

        def reset(self) -> None:
            """Closes the client's connection with a reset and no answer."""
            self.connection.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
            self.close_connection = True

        def reply(self, status: int, body: bytes, headers: dict) -> None:
            try:
                self.send_response(status)
                for k, v in headers.items():
                    self.send_header(k, v)
                self.send_header("Content-Length", str(len(body)))
                self.send_header("Connection", "close")
                self.end_headers()
                self.wfile.write(body)
            except OSError:
                self.close_connection = True  # the client has gone; the answer is logged

        def do_GET(self) -> None:
            self.handle_one("GET")

        def do_POST(self) -> None:
            self.handle_one("POST")

        def do_PUT(self) -> None:
            self.handle_one("PUT")

        def do_DELETE(self) -> None:
            self.handle_one("DELETE")

    return Forward


class Proxy:
    """The listening proxy, closed while the server is held and opened again when it is up."""

    def __init__(self, port: int, upstream: str, log: Log) -> None:
        self.port, self.handler, self.log = port, handler(upstream, log), log
        self.lock = threading.Lock()
        self.server: ThreadingHTTPServer | None = None
        self.open()

    def open(self) -> None:
        with self.lock:
            if self.server is None:
                self.server = ThreadingHTTPServer(("127.0.0.1", self.port), self.handler)
                self.port = self.server.server_address[1]  # port 0: the one bound, kept for reopening
                self.server.daemon_threads = True
                threading.Thread(target=self.server.serve_forever, daemon=True).start()

    def close(self) -> None:
        with self.lock:
            if self.server is not None:
                self.server.shutdown()
                self.server.server_close()  # requests already accepted are still answered
                self.server = None


def control(proxy: Proxy, log: Log):
    class Control(BaseHTTPRequestHandler):
        def log_message(self, *args) -> None:  # quiet
            pass

        def do_POST(self) -> None:
            mark = json.loads(self.rfile.read(int(self.headers.get("Content-Length") or 0)))["mark"]
            if mark == "hold":
                proxy.close()
            log.write({"t": now_ms(), "mark": mark})
            if mark == "up":
                proxy.open()
            self.send_response(204)
            self.end_headers()

    return Control


def main() -> None:
    port, control_port, upstream, path = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], Path(sys.argv[4])
    log = Log(path)
    proxy = Proxy(port, upstream, log)
    marks = ThreadingHTTPServer(("127.0.0.1", control_port), control(proxy, log))

    def stop(*_) -> None:
        log.lock.acquire()  # no line is half written
        os._exit(0)

    signal.signal(signal.SIGTERM, stop)
    # the ports bound (0 asks the system for free ones: no window in which another process takes
    # a port chosen for us), written whole before the file appears
    tmp = Path(f"{path}.ready.part")
    tmp.write_text(f"{proxy.port} {marks.server_address[1]}")
    os.replace(tmp, f"{path}.ready")
    marks.serve_forever()


if __name__ == "__main__":
    main()
