//! Controllable effects for the showcase and its tests (the same as examples/python/fakes.py):
//! each call's outcome comes from a script the test (or the showcase's `main`) sets, and a slow
//! call waits on a gate the test opens, never on a sleep.
//!
//! ```text
//! script.set("fetch", "b", 1, "fail");        // source b fails on its first attempt
//! script.set("fetch", "c", 1, "gate:c");      // source c waits until open_gate("c"), then ok
//! script.set("fetch", "d", 1, "gate:d:fail"); // waits, then fails
//! script.set("score", "e", 1, "value:20");    // returns 20
//! ```
//!
//! A gated call stops early when the agent cancels it (the engine says so on the next heartbeat).

use entelia_sdk::{EffectContext, EffectDef, EffectError};
use serde_json::{json, Value};
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

type Key = (String, String, u64);

#[derive(Default)]
struct State {
    outcomes: HashMap<Key, String>,
    calls: Vec<Key>,
    gates: HashMap<String, Arc<AtomicBool>>,
}

/// The script of the fake effects: shared by the effects made from it (clone it freely).
#[derive(Clone, Default)]
pub struct Script(Arc<Mutex<State>>);

impl Script {
    pub fn new() -> Script {
        Script::default()
    }

    fn state(&self) -> std::sync::MutexGuard<'_, State> {
        self.0.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// How the call of `kind` for `key` on `attempt` goes: `ok`, `fail`, `value:<json>`,
    /// `gate:<name>` or `gate:<name>:fail`.
    pub fn set(&self, kind: &str, key: &str, attempt: u64, how: &str) {
        self.state().outcomes.insert((kind.into(), key.into(), attempt), how.into());
    }

    /// The calls made so far: (kind, key, attempt).
    pub fn calls(&self) -> Vec<(String, String, u64)> {
        self.state().calls.clone()
    }

    fn gate(&self, name: &str) -> Arc<AtomicBool> {
        self.state().gates.entry(name.into()).or_default().clone()
    }

    pub fn open_gate(&self, name: &str) {
        self.gate(name).store(true, Ordering::SeqCst);
    }

    /// Release anything still waiting, and forget the script.
    pub fn reset(&self) {
        let mut s = self.state();
        for g in s.gates.values() {
            g.store(true, Ordering::SeqCst);
        }
        *s = State::default();
    }

    async fn play(&self, ctx: &EffectContext, kind: &str, key: &str, attempt: u64, value: Value) -> Result<Value, EffectError> {
        let how = {
            let mut s = self.state();
            s.calls.push((kind.into(), key.into(), attempt));
            s.outcomes.get(&(kind.into(), key.into(), attempt)).cloned().unwrap_or_else(|| "ok".into())
        };
        let mut how = how.as_str();
        if let Some(rest) = how.strip_prefix("gate:") {
            // "gate:NAME" (then ok) or "gate:NAME:fail"
            let (name, then) = rest.split_once(':').unwrap_or((rest, "ok"));
            let gate = self.gate(name);
            while !gate.load(Ordering::SeqCst) {
                if ctx.cancelled() {
                    return Err(EffectError::new("cancelled", format!("{kind} {key} was cancelled")));
                }
                tokio::time::sleep(Duration::from_millis(50)).await;
            }
            how = then;
        }
        if let Some(v) = how.strip_prefix("value:") {
            // a scripted result: "value:42"
            return serde_json::from_str(v).map_err(|e| EffectError::failed(e.to_string()));
        }
        if how == "fail" {
            return Err(EffectError::new("unavailable", format!("{kind} {key} failed (attempt {attempt})")).details(json!({"key": key})));
        }
        Ok(value)
    }
}

fn text(args: &Value, name: &str) -> Result<String, EffectError> {
    args[name].as_str().map(String::from).ok_or_else(|| EffectError::new("invalid", format!("{name} is a string")))
}

/// Fetch one source (scripted: ok, fail, or gated).
pub fn fetch(script: Script) -> EffectDef {
    EffectDef::new("demo:fetch", "1.0.0", "idempotent")
        .description("Fetch one source (scripted: ok, fail, or gated).")
        .input_schema(json!({"properties": {"source": {"title": "Source", "type": "string"},
                                            "attempt": {"default": 1, "title": "Attempt", "type": "integer"}},
                             "required": ["source"], "type": "object"}))
        .output_schema(json!({"additionalProperties": true, "type": "object"}))
        .handler(move |ctx, args| {
            let script = script.clone();
            async move {
                let source = text(&args, "source")?;
                let attempt = args["attempt"].as_u64().unwrap_or(1);
                let value = json!({"source": source, "attempt": attempt, "value": source.chars().count() * 10});
                script.play(&ctx, "fetch", &source, attempt, value).await
            }
        })
}

/// Score an item from 0 to 100 (scripted; the default is the item's length × 10).
pub fn score(script: Script) -> EffectDef {
    EffectDef::new("demo:score", "1.0.0", "read_only")
        .description("Score an item from 0 to 100 (scripted; the default is the item's length × 10).")
        .input_schema(json!({"properties": {"item": {"title": "Item", "type": "string"},
                                            "round": {"default": 1, "title": "Round", "type": "integer"}},
                             "required": ["item"], "type": "object"}))
        .output_schema(json!({"type": "integer"}))
        .handler(move |ctx, args| {
            let script = script.clone();
            async move {
                let item = text(&args, "item")?;
                let round = args["round"].as_u64().unwrap_or(1);
                let value = json!((item.chars().count() * 10).min(100));
                script.play(&ctx, "score", &item, round, value).await
            }
        })
}

/// The showcase's fake effects, played from `script`.
pub fn all(script: &Script) -> Vec<EffectDef> {
    vec![fetch(script.clone()), score(script.clone())]
}
