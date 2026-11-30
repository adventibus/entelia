//! The showcase graph on an engine, path by path (as examples/python/tests/test_showcase.py): a
//! revision loop that spawns new reviewers, a person who accepts or rejects when the rounds run
//! out, and a message that stops the run. Skipped without an engine binary (build
//! `entelia-engine` or set ENTELIA_ENGINE_BIN).

use entelia_sdk::{Client, Running, StartOptions};
use serde_json::{json, Value};
use showcase::fakes::Script;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant, SystemTime};

const WAIT: Duration = Duration::from_secs(60);
const SOURCES: [&str; 3] = ["alpha", "beta", "gamma"]; // scores (length × 10): 50, 40, 50 against a bar of 50

// ---- an engine process -----------------------------------------------------------------------

/// An engine on a fresh data folder, with short leases (a cancel reaches a running effect on the
/// next heartbeat, in a second); killed (and its folder removed) when dropped.
struct Engine {
    url: String,
    data: PathBuf,
    process: Child,
}

fn binary() -> Option<PathBuf> {
    let found = match std::env::var("ENTELIA_ENGINE_BIN") {
        Ok(b) if !b.is_empty() => PathBuf::from(b),
        _ => Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../target/debug/entelia-engine"),
    };
    found.is_file().then_some(found)
}

impl Engine {
    async fn start() -> Option<Engine> {
        static STARTED: AtomicUsize = AtomicUsize::new(0);
        let Some(bin) = binary() else {
            eprintln!("skipped: no engine binary (build entelia-engine or set ENTELIA_ENGINE_BIN)");
            return None;
        };
        let port = std::net::TcpListener::bind("127.0.0.1:0").ok()?.local_addr().ok()?.port();
        let nanos = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).map_or(0, |d| d.as_nanos());
        let n = STARTED.fetch_add(1, Ordering::SeqCst);
        let data = std::env::temp_dir().join(format!("entelia-showcase-rs-{}-{nanos}-{n}", std::process::id()));
        std::fs::create_dir_all(&data).ok()?;
        let log = std::fs::File::create(data.join("engine.log")).ok()?;
        let process = Command::new(bin)
            .args(["serve", "--port", &port.to_string(), "--data-dir"])
            .arg(data.join("data"))
            .envs([("ENTELIA_BEAT_TTL", "3"), ("ENTELIA_STEP_TTL", "5"), ("ENTELIA_INVOCATION_TTL", "6")])
            .stdout(Stdio::from(log.try_clone().ok()?))
            .stderr(Stdio::from(log))
            .spawn()
            .expect("the engine starts");
        let engine = Engine { url: format!("http://127.0.0.1:{port}"), data, process };
        let client = Client::new(&engine.url);
        let deadline = Instant::now() + Duration::from_secs(30);
        while client.health().await.is_err() {
            assert!(Instant::now() < deadline, "the engine did not answer: {}", std::fs::read_to_string(engine.data.join("engine.log")).unwrap_or_default());
            tokio::time::sleep(Duration::from_millis(100)).await;
        }
        Some(engine)
    }
}

impl Drop for Engine {
    fn drop(&mut self) {
        let _ = self.process.kill();
        let _ = self.process.wait();
        let _ = std::fs::remove_dir_all(&self.data);
    }
}

// ---- helpers ---------------------------------------------------------------------------------

async fn serve(engine: &Engine, script: &Script) -> Running {
    showcase::worker(&engine.url, script).start().await.expect("the worker opens a session")
}

async fn start(client: &Client, input: Value, run: &str) -> String {
    let options = StartOptions { run: Some(run.into()), ..StartOptions::default() };
    client.start_with("demo:board", input, options).await.unwrap()["run"].as_str().unwrap().to_string()
}

/// (from, action, to) of every commit of the run's root agent, in order.
async fn committed(client: &Client, run: &str) -> Vec<(String, String, String)> {
    let (mut out, mut cursor) = (vec![], 0);
    loop {
        let page = client.steps(run, cursor, 500).await.unwrap();
        for e in page["items"].as_array().unwrap() {
            if e["kind"] == "step.committed" && e["detail"]["agent"] == run {
                let d = &e["detail"];
                out.push((d["from"].as_str().unwrap().into(), d["action"].as_str().unwrap().into(), d["to"].as_str().unwrap().into()));
            }
        }
        match page["next"].as_u64().or_else(|| page["next"].as_str().and_then(|s| s.parse().ok())) {
            Some(next) => cursor = next,
            None => return out,
        }
    }
}

fn step(from: &str, action: &str, to: &str) -> (String, String, String) {
    (from.into(), action.into(), to.into())
}

// ---- the paths -------------------------------------------------------------------------------

#[test]
fn the_definitions_are_the_python_showcases() {
    assert_eq!(
        showcase::reviewer().canonical(),
        r#"{"description":"Scores one item: passes it (score at least the bar), sends it back, or fails.","imports":{"score":{"effect":"demo:score","range":"*"}},"input_schema":null,"kind":"agent","name":"demo:reviewer","start":"ask","states":{"ask":{"to":["judge"],"uses":{"score":1}},"judge":{"to":["finish","fail"],"uses":{}}},"version":"0.0.1","workspace":"none"}"#
    );
    assert_eq!(
        showcase::board().canonical(),
        r#"{"description":"Collects answers from sources, has each reviewed by a child agent, and decides.","imports":{"ask":{"effect":"human:ask","range":"*"},"fetch":{"effect":"demo:fetch","range":"*"},"reviewer":{"agent":"demo:reviewer","range":"*"}},"input_schema":null,"kind":"agent","name":"demo:board","start":"collect","states":{"collect":{"to":["gather"],"uses":{"fetch":8}},"decide":{"to":["report","rejected"],"uses":{}},"escalate":{"to":["decide"],"uses":{"ask":1}},"gather":{"to":["review","escalate","report"],"uses":{}},"rejected":{"to":["fail"],"uses":{}},"report":{"to":["finish"],"uses":{}},"review":{"to":["tally"],"uses":{"reviewer":8}},"tally":{"to":["report","collect","escalate"],"uses":{}}},"version":"0.0.1","workspace":"none"}"#
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn a_revision_goes_around_again_with_new_reviewers() {
    let Some(engine) = Engine::start().await else { return };
    let script = Script::new();
    script.set("score", "beta", 2, "value:80"); // beta fails the bar in round 1, passes in round 2
    let worker = serve(&engine, &script).await;
    let client = Client::new(&engine.url);
    let run = start(&client, json!({"sources": SOURCES}), "rs-sc1").await;
    let row = client.wait(&run, WAIT).await.unwrap();
    assert_eq!(row["status"], "done", "{row}");
    assert_eq!(row["result"]["rounds"], 2);
    assert_eq!(
        row["result"]["verdicts"],
        json!([{"alpha": "pass", "beta": "revise", "gamma": "pass"}, {"alpha": "pass", "beta": "pass", "gamma": "pass"}])
    );
    let steps = committed(&client, &run).await;
    assert!(steps.contains(&step("tally", "join", "collect")), "the loop: {steps:?}");
    let spawns: Vec<_> = steps.iter().filter(|s| s.1 == "spawn").cloned().collect();
    assert_eq!(spawns, vec![step("review", "spawn", "tally"); 2]);
    let detail = client.run(&run).await.unwrap();
    let kids: Vec<&Value> = detail["agents"].as_array().unwrap().iter().filter(|a| a["parent"] == run.as_str()).collect();
    assert_eq!(kids.len(), 6); // three reviewers per round
    assert!(kids.iter().all(|a| a["how"] == "finish"), "{kids:?}");
    worker.stop_within(Duration::from_secs(5)).await;
}

async fn a_person_decides(accept: bool, status: &str) {
    let Some(engine) = Engine::start().await else { return };
    let script = Script::new();
    let worker = serve(&engine, &script).await;
    let client = Client::new(&engine.url);
    // beta never reaches the bar: two rounds, then a person
    let run = start(&client, json!({"sources": SOURCES, "rounds": 2}), &format!("rs-sc3-{accept}")).await;
    let row = client.wait(&run, WAIT).await.unwrap();
    assert_eq!(row["status"], "attention", "{row}");
    let tasks = client.tasks().await.unwrap();
    let task = tasks["items"].as_array().unwrap().iter().find(|t| t["run"] == run.as_str()).expect("a task for the run").clone();
    assert!(task["question"].as_str().unwrap().starts_with("Round 2 did not pass"), "{task}");
    client.answer(&run, task["id"].as_str().unwrap(), json!(accept)).await.unwrap();
    let end = client.wait_until(&run, WAIT, &[]).await.unwrap();
    assert_eq!(end["status"], status, "{end}");
    if accept {
        assert_eq!(end["result"]["rounds"], 2);
    }
    worker.stop_within(Duration::from_secs(5)).await;
}

#[tokio::test(flavor = "multi_thread")]
async fn a_person_accepts_when_the_rounds_run_out() {
    a_person_decides(true, "done").await;
}

#[tokio::test(flavor = "multi_thread")]
async fn a_person_rejects_when_the_rounds_run_out() {
    a_person_decides(false, "failed").await;
}

#[tokio::test(flavor = "multi_thread")]
async fn a_message_stops_the_run_and_cancels_what_runs() {
    let Some(engine) = Engine::start().await else { return };
    let script = Script::new();
    for s in SOURCES {
        script.set("fetch", s, 1, &format!("gate:{s}"));
    }
    let worker = serve(&engine, &script).await;
    let client = Client::new(&engine.url);
    let run = start(&client, json!({"sources": SOURCES}), "rs-sc4").await;
    let deadline = Instant::now() + Duration::from_secs(30);
    while !committed(&client, &run).await.contains(&step("collect", "emit", "gather")) {
        assert!(Instant::now() < deadline, "the fetches were not emitted");
        tokio::time::sleep(Duration::from_millis(100)).await;
    }
    client.send(&run, json!("stop"), None).await.unwrap();
    let row = client.wait(&run, WAIT).await.unwrap();
    assert_eq!(row["status"], "done", "{row}");
    assert_eq!(row["result"]["stopped"], true);
    assert_eq!(row["result"]["items"], json!([]));
    assert!(committed(&client, &run).await.contains(&step("gather", "cancel", "report")));
    script.reset(); // release anything still waiting
    worker.stop_within(Duration::from_secs(5)).await;
}
