//! The `entelia-server` binary: `init`, `serve` over TCP, `verify`, `backup` under load
//! (`store-sqlite.md` SQ-5), token files created private, SIGTERM, usage and configuration errors.

mod common;

use std::io::{Read as _, Write as _};
use std::net::TcpStream;
use std::path::Path;
use std::process::{Child, Command, Output, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::{Duration, Instant};

use common::{payload, ring};
use serde_json::{Value, json};

const BIN: &str = env!("CARGO_BIN_EXE_entelia-server");

/// Runs a command that must end by itself: one that has not after two minutes is killed and fails the
/// test, so a server that starts although it must refuse is a failure and not a hang.
fn run(dir: &Path, args: &[&str]) -> Output {
    let mut command = Command::new(BIN);
    command.args(args).current_dir(dir).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = command.spawn().unwrap();
    fn read(mut from: impl std::io::Read + Send + 'static) -> std::thread::JoinHandle<Vec<u8>> {
        std::thread::spawn(move || {
            let mut all = vec![];
            from.read_to_end(&mut all).unwrap();
            all
        })
    }
    let (stdout, stderr) = (read(child.stdout.take().unwrap()), read(child.stderr.take().unwrap()));
    let deadline = Instant::now() + Duration::from_secs(120);
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if Instant::now() > deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            let said = String::from_utf8_lossy(&stderr.join().unwrap()).into_owned();
            let what = match args.first() {
                Some(&"serve") => "the server started although it had to refuse",
                _ => "the command did not end",
            };
            panic!("{what}: {args:?}: {said}");
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    Output { status, stdout: stdout.join().unwrap(), stderr: stderr.join().unwrap() }
}

fn free_port() -> u16 {
    std::net::TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port()
}

/// One HTTP/1.1 request on a fresh connection; returns the status and the JSON body (or null).
fn http(
    port: u16,
    method: &str,
    path: &str,
    token: &str,
    body: Option<&Value>,
) -> std::io::Result<(u16, Value)> {
    let mut stream = TcpStream::connect(("127.0.0.1", port))?;
    stream.set_read_timeout(Some(Duration::from_secs(30)))?;
    let body = body.map(Value::to_string).unwrap_or_default();
    write!(
        stream,
        "{method} {path} HTTP/1.1\r\nHost: localhost\r\nAuthorization: Bearer {token}\r\n\
         Content-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
        body.len()
    )?;
    let mut response = String::new();
    stream.read_to_string(&mut response)?;
    let status = response.split(' ').nth(1).and_then(|s| s.parse().ok()).unwrap_or(0);
    let (head, rest) = response.split_once("\r\n\r\n").unwrap_or((&response, ""));
    // The body may be chunked; the tests only send requests whose answers have a length.
    assert!(!head.to_ascii_lowercase().contains("transfer-encoding: chunked"), "{head}");
    let value = if rest.is_empty() { Value::Null } else { serde_json::from_str(rest).unwrap() };
    Ok((status, value))
}

struct Serving {
    child: Child,
    port: u16,
    worker: String,
    admin: String,
}

impl Serving {
    fn start(dir: &Path) -> Serving {
        let child = Command::new(BIN)
            .args(["serve", "--config", "server.toml"])
            .current_dir(dir)
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let port = std::fs::read_to_string(dir.join("port")).unwrap().parse().unwrap();
        let deadline = Instant::now() + Duration::from_secs(20);
        // Any answer, here the refusal of no token. A connection alone does not show that it serves:
        // the port is bound before the store is opened and the token files are created.
        while http(port, "GET", "/v1/admin/snapshot", "", None).is_err() {
            assert!(Instant::now() < deadline, "the server did not start listening");
            std::thread::sleep(Duration::from_millis(20));
        }
        let read = |f: &str| std::fs::read_to_string(dir.join(f)).unwrap().trim().to_string();
        Serving { child, port, worker: read("worker.token"), admin: read("admin.token") }
    }

    fn engine(&self, op: &str, body: &Value) -> (u16, Value) {
        http(self.port, "POST", &format!("/v1/engine/{op}"), &self.worker, Some(body)).unwrap()
    }

    fn admin(&self, op: &str) -> Value {
        let (status, body) = http(self.port, "GET", &format!("/v1/admin/{op}"), &self.admin, None).unwrap();
        assert_eq!(status, 200, "{body}");
        body
    }

    /// SIGTERM, then the exit status and what the server logged.
    fn terminate(mut self) -> (std::process::ExitStatus, String) {
        let pid = self.child.id().to_string();
        assert!(Command::new("kill").args(["-TERM", &pid]).status().unwrap().success());
        let deadline = Instant::now() + Duration::from_secs(20);
        let status = loop {
            if let Some(status) = self.child.try_wait().unwrap() {
                break status;
            }
            assert!(Instant::now() < deadline, "the server did not stop on SIGTERM");
            std::thread::sleep(Duration::from_millis(20));
        };
        let mut log = String::new();
        self.child.stderr.take().unwrap().read_to_string(&mut log).unwrap();
        (status, log)
    }
}

/// A test that fails leaves no server running.
impl Drop for Serving {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// A working directory with `m0.json` and `server.toml` (relative paths, a free port, no token
/// files: `serve` creates them).
fn workdir() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let port = free_port();
    std::fs::write(dir.path().join("port"), port.to_string()).unwrap();
    std::fs::write(dir.path().join("m0.json"), ring(4, 1).to_string()).unwrap();
    let config = format!(
        "[store]\npath = \"state.db\"\n\n[server]\nlisten = \"127.0.0.1:{port}\"\n\n\
         [checkpoint]\ninterval_records = 50\n\n[log]\nlevel = \"info\"\nformat = \"text\"\n"
    );
    std::fs::write(dir.path().join("server.toml"), config).unwrap();
    dir
}

fn ok(output: &Output) -> String {
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8_lossy(&output.stdout).into_owned()
}

#[test]
fn init_serve_backup_under_load_verify_and_restart() {
    backup_under_load(false);
}

/// The same with the archiver on (`store-sqlite.md` §4.3): records below each checkpoint move to
/// segment files while Workers commit and backups run; every backup carries the segments it
/// names, and verifies and restarts with them.
#[test]
fn backup_under_load_with_the_archiver_running() {
    backup_under_load(true);
}

fn backup_under_load(archiving: bool) {
    let dir = workdir();
    let d = dir.path();
    if archiving {
        let mut config = std::fs::read_to_string(d.join("server.toml")).unwrap();
        config.push_str("\n[archive]\nsegment_records = 20\ninterval_ms = 100\n");
        std::fs::write(d.join("server.toml"), config).unwrap();
    }
    assert!(
        ok(&run(d, &["init", "--initial", "m0.json", "--config", "server.toml"])).contains("initialized")
    );
    // A second init does not overwrite the store.
    let again = run(d, &["init", "--initial", "m0.json", "--config", "server.toml"]);
    assert!(!again.status.success());

    let server = Arc::new(Serving::start(d));
    #[cfg(unix)]
    for token in ["worker.token", "admin.token"] {
        use std::os::unix::fs::PermissionsExt as _;
        let mode = std::fs::metadata(d.join(token)).unwrap().permissions().mode();
        assert_eq!(mode & 0o777, 0o600, "{token}");
    }

    // Load: Workers acquire, commit and release over HTTP while the backups run.
    let stop = Arc::new(AtomicBool::new(false));
    let commits = Arc::new(AtomicU64::new(0));
    let load: Vec<_> = (0..3)
        .map(|w| {
            let (server, stop, commits) = (Arc::clone(&server), Arc::clone(&stop), Arc::clone(&commits));
            std::thread::spawn(move || {
                let worker = format!("w{w}");
                let mut i = 0u64;
                while !stop.load(Ordering::Relaxed) {
                    i += 1;
                    let executor = format!("gen:{}", (w + i) % 4);
                    let (status, a) = server.engine(
                        "acquire",
                        &json!({"worker": worker, "executor": executor, "lease_ms": 60_000}),
                    );
                    if status != 200 {
                        continue;
                    }
                    let body = json!({"executor": executor, "worker": worker, "right": a["right"], "n": 0,
                        "steps": [{"op": "comp", "data": payload(&[&format!("{worker}-{i}")])}]});
                    let (status, c) = server.engine("commit", &body);
                    assert_eq!(status, 200, "{c}");
                    commits.fetch_add(1, Ordering::Relaxed);
                    let (status, _) = server.engine(
                        "release",
                        &json!({"executor": executor, "worker": worker, "right": a["right"]}),
                    );
                    assert_eq!(status, 204);
                }
            })
        })
        .collect();
    let mut backups = vec![];
    for k in 0..3 {
        std::thread::sleep(Duration::from_millis(300));
        let name = format!("backup-{k}.db");
        let before = commits.load(Ordering::Relaxed);
        let out = ok(&run(d, &["backup", &name, "--config", "server.toml"]));
        assert!(out.contains("verified"), "{out}");
        backups.push((name, before));
    }
    stop.store(true, Ordering::Relaxed);
    for t in load {
        t.join().unwrap();
    }
    let total = commits.load(Ordering::Relaxed);
    assert!(total > 30, "the load made progress: {total}");
    let journal_length = server.admin("snapshot")["journal"].as_array().unwrap().len() as u64;
    assert_eq!(journal_length, total);
    let archived = std::fs::read_dir(d.join("state.db.archive")).map(|d| d.count()).unwrap_or(0);
    assert_eq!(archived > 0, archiving, "segment files: {archived}");

    // SIGTERM: a clean stop.
    let server = Arc::into_inner(server).unwrap();
    let (status, log) = server.terminate();
    assert!(status.success(), "{status}: {log}");
    assert!(log.contains("shutting down"), "{log}");

    // Every backup opens, verifies, and holds a prefix of the history no shorter than the
    // commits acknowledged before it started.
    for (name, acknowledged) in &backups {
        assert!(ok(&run(d, &["verify", "--state", name, "--config", "server.toml"])).contains("verified"));
        let copy = d.join(format!("{name}.dir"));
        std::fs::create_dir(&copy).unwrap();
        std::fs::copy(d.join(name), copy.join("state.db")).unwrap();
        if let Ok(files) = std::fs::read_dir(d.join(format!("{name}.archive"))) {
            std::fs::create_dir(copy.join("state.db.archive")).unwrap();
            for f in files {
                let f = f.unwrap().path();
                std::fs::copy(&f, copy.join("state.db.archive").join(f.file_name().unwrap())).unwrap();
            }
        }
        let config = common::config_in(&copy);
        let engine = entelia_server::serve::open_engine(&config, Default::default()).unwrap();
        let (_, length) = engine.position().unwrap();
        assert!(*acknowledged <= length && length <= total, "{name}: {acknowledged} ≤ {length} ≤ {total}");
    }
    assert!(ok(&run(d, &["verify", "--config", "server.toml"])).contains("verified"));

    // A restart serves the same state.
    let server = Serving::start(d);
    let snapshot = server.admin("snapshot");
    assert_eq!(snapshot["journal"].as_array().unwrap().len() as u64, total);
    assert!(server.terminate().0.success());
}

#[test]
fn usage_and_configuration_errors() {
    let dir = workdir();
    let d = dir.path();
    for args in [&[][..], &["serve", "--bogus"], &["serve", "--config"]] {
        let out = run(d, args);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(String::from_utf8_lossy(&out.stderr).contains("usage:"), "{args:?}");
    }
    let out = run(d, &["frobnicate"]);
    assert_eq!(out.status.code(), Some(1));
    // An unknown key, an unsupported backend: refused with the key named.
    for (text, named) in
        [("[server]\nport = 1\n", "port"), ("[store]\nbackend = \"postgres\"\n", "store.backend")]
    {
        std::fs::write(d.join("bad.toml"), text).unwrap();
        let out = run(d, &["serve", "--config", "bad.toml"]);
        assert_eq!(out.status.code(), Some(1));
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(named),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    // init without --initial; an invalid M0 leaves no store behind; serve without a store.
    assert_eq!(run(d, &["init"]).status.code(), Some(1));
    std::fs::write(d.join("bad.json"), json!({"executors": [], "channels": [{"id": 0, "plus": {"owner": 5, "payload": []}, "minus": {"owner": 5, "payload": []}}]}).to_string()).unwrap();
    let out = run(d, &["init", "--initial", "bad.json", "--state", "x.db"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(!d.join("x.db").exists());
    let out = run(d, &["serve", "--config", "server.toml"]);
    assert_eq!(out.status.code(), Some(1), "{}", String::from_utf8_lossy(&out.stderr));
}

/// `credentials`: add, list, disable and the recovery step `disable-all`, on the store directly.
#[test]
fn credentials_are_managed_on_the_store() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("m0.json"), ring(2, 0).to_string()).unwrap();
    assert!(run(dir.path(), &["init", "--initial", "m0.json"]).status.success());
    let digest = |c: char| c.to_string().repeat(64);
    let ok = |args: &[&str]| {
        let out = run(dir.path(), args);
        assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap()
    };
    assert!(ok(&["credentials", "add", "a", &digest('a'), "t1"]).starts_with("added"));
    assert!(ok(&["credentials", "add", "a", &digest('a'), "t1"]).starts_with("already there"));
    let refused = run(dir.path(), &["credentials", "add", "b", &digest('a')]);
    assert!(!refused.status.success(), "a token is used once");
    ok(&["credentials", "add", "b", &digest('b')]);
    assert!(ok(&["credentials", "disable", "a"]).contains("disabled"));
    let listed = ok(&["credentials", "list"]);
    assert!(listed.contains("a\tdisabled at") && listed.contains("b\tenabled"), "{listed}");
    assert!(ok(&["credentials", "disable-all"]).starts_with("1 credentials disabled"));
    assert!(!ok(&["credentials", "list"]).contains("enabled"));
    assert!(!run(dir.path(), &["credentials", "add", "c", "zz"]).status.success());
    assert!(!run(dir.path(), &["credentials", "frobnicate"]).status.success());
}

/// A store whose rows that decide access are damaged (`store-sqlite.md` §4.9): `verify` says so, a
/// backup of it is refused and removed, the credentials cannot be changed, and no server starts on it.
#[test]
fn a_store_with_a_damaged_credential_is_refused_by_every_command() {
    let dir = workdir();
    let d = dir.path();
    ok(&run(d, &["init", "--initial", "m0.json", "--config", "server.toml"]));
    ok(&run(d, &["credentials", "add", "a", &"01".repeat(32), "--config", "server.toml"]));
    ok(&run(d, &["credentials", "disable", "a", "--config", "server.toml"]));
    ok(&run(d, &["verify", "--config", "server.toml"]));
    let raw = rusqlite::Connection::open(d.join("state.db")).unwrap();
    assert_eq!(raw.execute("UPDATE worker_credential SET disabled = NULL", []).unwrap(), 1);
    drop(raw);
    for command in [
        vec!["verify"],
        vec!["backup", "copy.db"],
        vec!["credentials", "list"],
        vec!["credentials", "add", "b", &"02".repeat(32)],
        vec!["serve"],
    ] {
        let out = run(d, &[&command[..], &["--config", "server.toml"]].concat());
        let said = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{command:?}");
        assert!(said.contains("the credential \\\"a\\\" differs from its digest"), "{command:?}: {said}");
    }
    assert!(!d.join("copy.db").exists(), "no backup of a damaged store is kept");
}

/// A disable that cannot get the store's write lock (`store-sqlite.md` §3.2) fails, says that nothing
/// was disabled and what to do, and has disabled nothing; repeated once the lock is free, it succeeds.
#[test]
fn a_disable_that_does_not_get_the_write_lock_says_that_nothing_was_disabled() {
    let dir = workdir();
    let d = dir.path();
    ok(&run(d, &["init", "--initial", "m0.json", "--config", "server.toml"]));
    ok(&run(d, &["credentials", "add", "a", &"01".repeat(32), "--config", "server.toml"]));
    let other = rusqlite::Connection::open(d.join("state.db")).unwrap();
    for command in [&["credentials", "disable", "a"][..], &["credentials", "disable-all"]] {
        let command = [command, &["--config", "server.toml"]].concat();
        other.execute_batch("BEGIN IMMEDIATE").unwrap();
        let out = run(d, &command);
        let said = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{command:?}: {said}");
        assert!(said.contains("nothing was changed"), "{command:?}: {said}");
        assert!(said.contains("repeat the command, or use the admin API"), "{command:?}: {said}");
        assert!(out.stdout.is_empty(), "{command:?}: {}", String::from_utf8_lossy(&out.stdout));
        other.execute_batch("ROLLBACK").unwrap();
        assert!(ok(&run(d, &["credentials", "list", "--config", "server.toml"])).contains("a\tenabled"));
    }
    assert!(ok(&run(d, &["credentials", "disable", "a", "--config", "server.toml"])).contains("disabled"));
}
