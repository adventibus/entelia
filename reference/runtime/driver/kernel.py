"""The kernel oracle process, with a journal: every accepted command is recorded, and `crash()` replaces the process
by a fresh one that replays the journal (a simulated engine crash: logical state survives, work in flight is lost)."""
import json, os, subprocess

KERNEL = os.environ.get("ENTELIA_KERNEL") or os.path.join(os.path.dirname(__file__), "..", "kernel", ".lake", "build", "bin", "entelia-kernel")
# ENTELIA_KERNEL_TRACE=<file>: append every command sent (refused ones and dumps included) — the Lean–Rust conformance corpus
TRACE = os.environ.get("ENTELIA_KERNEL_TRACE")


def canon(v):
    """Canonical JSON text (spec/types: sorted keys, no whitespace)."""
    return json.dumps(v, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


class Kernel:
    def __init__(self):
        self.journal = []
        self._start()

    def _start(self):
        if TRACE:  # a fresh kernel process: the corpus resets the state here
            with open(TRACE, "a") as f:
                f.write("#reset\n")
        self.proc = subprocess.Popen([KERNEL], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)

    def _send(self, cmd):
        if TRACE:
            with open(TRACE, "a") as f:
                f.write(canon(cmd) + "\n")
        self.proc.stdin.write(canon(cmd) + "\n")
        self.proc.stdin.flush()
        return json.loads(self.proc.stdout.readline())

    def call(self, cmd):
        r = self._send(cmd)
        if "error" in r:
            raise RuntimeError(f"kernel error {r['error']} for {cmd}")
        if r.get("ok") and cmd["cmd"] != "dump":
            self.journal.append(cmd)
        return r.get("ok", False)

    def dump(self):
        return self._send({"cmd": "dump"})["state"]

    def crash(self):
        """Kill the kernel and recover it from the journal."""
        self.proc.kill()
        self.proc.wait()
        self._start()
        for cmd in self.journal:
            assert self._send(cmd)["ok"], f"replay refused {cmd}"

    def close(self):
        self.proc.stdin.close()
        self.proc.wait()
