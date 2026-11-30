//! The showcase on an engine: serves `demo:board`, `demo:reviewer` and the fake effects, runs one
//! board (beta is sent back in round 1 and passes in round 2), and prints how it ended.
//!
//!   entelia-engine serve --port 8080 --data-dir .entelia &
//!   cargo run -p showcase -- --url http://127.0.0.1:8080

use entelia_sdk::Client;
use serde_json::json;
use showcase::fakes::Script;
use std::time::Duration;

#[tokio::main]
async fn main() -> entelia_sdk::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let url = args.iter().position(|a| a == "--url").and_then(|i| args.get(i + 1)).cloned().unwrap_or_else(|| "http://127.0.0.1:8080".into());
    let script = Script::new();
    script.set("score", "beta", 1, "value:20"); // beta is sent back in round 1...
    script.set("score", "beta", 2, "value:80"); // ...and passes in round 2
    let worker = showcase::worker(&url, &script).start().await?;
    let client = Client::new(&url);
    let started = client.start("demo:board", json!({"sources": ["alpha", "beta", "gamma"], "bar": 50})).await;
    let ended = match started {
        Ok(run) => client.wait(run["run"].as_str().unwrap_or_default(), Duration::from_secs(60)).await,
        Err(e) => Err(e),
    };
    worker.stop_within(Duration::from_secs(5)).await;
    let row = ended?;
    let status = row["status"].as_str().unwrap_or_default();
    println!("{status} {}", if status == "attention" { &row["attention"] } else { &row["result"] });
    Ok(())
}
