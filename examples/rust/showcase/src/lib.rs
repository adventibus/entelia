//! The SDK in one agent graph (the same agents as examples/python/showcase.py, with the same
//! canonical definitions): async effects with a deadline, state branches chosen from what came
//! back, child agents spawned and joined, a loop that goes around again, a person asked when the
//! agents cannot decide, and messages that change the plan while it runs.
//!
//! ```text
//! collect ──emit fetches + deadline──▶ gather
//! gather   quorum of answers        ──join──▶ review
//!          deadline, some answers   ──join──▶ review       (partial)
//!          nothing usable           ──join──▶ escalate
//!          a "stop" message         ──cancel what runs──▶ report
//! review   ──spawn one Reviewer per answer──▶ tally
//! tally    every reviewer ended     ──join──▶ report       (all passed)
//!                                   ──join──▶ collect      (some to revise: another round)
//!                                   ──join──▶ escalate     (rounds used up)
//! escalate ──emit human:ask + timer──▶ decide
//! decide   answered ──▶ report or rejected;  no answer in time ──▶ rejected
//!
//! Reviewer (child): scores its item (an effect), then passes it, sends it back, or fails.
//! ```
//!
//! Every arrow is one durable transition; every wait is `pending` until an event (a resolution, a
//! timer, a message, a child's end) wakes the state again.

pub mod fakes;

use entelia_sdk::{all, any, call, child, first, quorum, timer, AgentDef, Context, Cond, Error, StateDecl, Transition, Worker, FAIL, FINISH};
use serde_json::{json, Value};

/// Scores one item: passes it (score at least the bar), sends it back, or fails.
pub fn reviewer() -> AgentDef {
    AgentDef::new("demo:reviewer", "0.0.1")
        .description("Scores one item: passes it (score at least the bar), sends it back, or fails.")
        .import_effect("score", "demo:score", "*")
        .state("ask", StateDecl::start().to(["judge"]).uses("score", 1), |ctx| {
            Ok(ctx.emit([call("score", json!({"item": ctx.input["item"], "round": ctx.input["round"]}))], "score", "judge")?)
        })
        .state("judge", StateDecl::new().to([FINISH, FAIL]), |ctx| {
            let s = ctx.promises("score");
            if !s.all_resolved() {
                return Ok(ctx.pending());
            }
            if !s[0].ok() {
                return Ok(ctx.fail(json!({"item": ctx.input["item"], "error": s[0].error}))?);
            }
            let bar = ctx.input["bar"].as_f64().unwrap_or(50.0);
            let verdict = if s[0].value.as_f64().unwrap_or(0.0) >= bar { "pass" } else { "revise" };
            Ok(ctx.finish(json!({"item": ctx.input["item"], "score": s[0].value, "verdict": verdict}))?)
        })
}

/// A number of the agent's data (0 if it has none yet).
fn num(ctx: &Context, key: &str) -> u64 {
    ctx.data.get(key).and_then(Value::as_u64).unwrap_or(0)
}

/// A field of the agent's data, or `default`.
fn field(ctx: &Context, key: &str, default: Value) -> Value {
    ctx.data.get(key).cloned().unwrap_or(default)
}

/// Join `cond` and go `to`, keeping the sources that answered ok among what it takes.
fn take(ctx: &mut Context, cond: Cond, to: &str) -> Result<Transition, Error> {
    let taken = ctx.promises_by_ids(ctx.evaluate(&cond).1)?;
    let items: Vec<Value> = taken.effects().ok().iter().map(|p| p.value["source"].clone()).collect();
    ctx.data.insert("items".into(), json!(items));
    Ok(ctx.join(&cond, to)?)
}

/// Collects answers from sources, has each reviewed by a child agent, and decides.
pub fn board() -> AgentDef {
    AgentDef::new("demo:board", "0.0.1")
        .description("Collects answers from sources, has each reviewed by a child agent, and decides.")
        .import_effect("fetch", "demo:fetch", "*")
        .import_agent("reviewer", "demo:reviewer", "*")
        .import_effect("ask", "human:ask", "*")
        // ---- async effects, bounded by a timer -----------------------------------------------
        .state("collect", StateDecl::start().to(["gather"]).uses("fetch", 8), |ctx| {
            let round = num(ctx, "round") + 1;
            ctx.data.insert("round".into(), json!(round));
            ctx.data.insert("since".into(), json!(ctx.step)); // this round's promises: created from this step on
            let sources = ctx.input["sources"].as_array().cloned().unwrap_or_default();
            let mut items: Vec<_> = sources.iter().map(|s| call("fetch", json!({"source": s, "attempt": round}))).collect();
            items.push(timer(ctx.input["deadline"].as_f64().unwrap_or(30.0)));
            Ok(ctx.emit(items, "fetch", "gather")?)
        })
        // ---- branching on what came back -----------------------------------------------------
        .state("gather", StateDecl::new().to(["review", "escalate", "report"]), |ctx| {
            let now = ctx.promises("fetch").since(num(ctx, "since"));
            let (answers, deadline) = (now.effects().unjoined(), now.timers());
            if ctx.messages.iter().any(|m| m["body"] == "stop") {
                // a person changed the plan
                let running: Vec<String> = answers.iter().filter(|p| !p.resolved()).map(|p| p.id.clone()).collect();
                ctx.data.insert("stopped".into(), json!(true));
                let messages = ctx.messages.clone();
                if !running.is_empty() {
                    return Ok(ctx.cancel(ctx.promises_by_ids(&running)?, "report")?.consume(messages));
                }
                return Ok(ctx.go("report")?.consume(messages));
            }
            let sources = ctx.input["sources"].as_array().map_or(0, Vec::len) as u64;
            let need = ctx.input["quorum"].as_u64().unwrap_or(sources) as u32;
            if ctx.joinable(&quorum(need, &answers)) {
                return take(ctx, quorum(need, &answers), "review");
            }
            if deadline.all_resolved() {
                // out of time: go on with what answered, if anything did
                let usable = answers.ok_count() > 0;
                return take(ctx, all(&deadline) | any(&answers), if usable { "review" } else { "escalate" });
            }
            if answers.all_resolved() && answers.ok_count() == 0 {
                return take(ctx, all(&answers), "escalate");
            }
            Ok(ctx.pending())
        })
        // ---- agents as workers: spawn, then join their ends ----------------------------------
        .state("review", StateDecl::new().to(["tally"]).uses("reviewer", 8), |ctx| {
            let (bar, round) = (ctx.input.get("bar").cloned().unwrap_or(json!(50)), num(ctx, "round"));
            let items = field(ctx, "items", json!([]));
            let kids: Vec<_> = items.as_array().into_iter().flatten().map(|i| child("reviewer", json!({"item": i, "round": round, "bar": bar}))).collect();
            Ok(ctx.spawn(kids, &format!("review-{round}"), "tally")?)
        })
        .state("tally", StateDecl::new().to(["report", "collect", "escalate"]), |ctx| {
            let round = num(ctx, "round");
            let reviews = ctx.promises(&format!("review-{round}"));
            if !ctx.joinable(&all(&reviews)) {
                return Ok(ctx.pending()); // runs again as each reviewer ends
            }
            let verdicts: Vec<Value> = reviews.iter().map(|r| if r.ok() { r.value["verdict"].clone() } else { json!("failed") }).collect();
            let items = field(ctx, "items", json!([]));
            let these: serde_json::Map<String, Value> =
                items.as_array().into_iter().flatten().zip(&verdicts).map(|(i, v)| (i.as_str().unwrap_or_default().to_string(), v.clone())).collect();
            let mut all_verdicts = field(ctx, "verdicts", json!([]));
            all_verdicts.as_array_mut().expect("verdicts is a list").push(Value::Object(these));
            ctx.data.insert("verdicts".into(), all_verdicts);
            if verdicts.iter().all(|v| v == "pass") {
                return Ok(ctx.join(&all(&reviews), "report")?);
            }
            if round < ctx.input["rounds"].as_u64().unwrap_or(2) {
                return Ok(ctx.join(&all(&reviews), "collect")?); // a loop: another round, new children
            }
            Ok(ctx.join(&all(&reviews), "escalate")?)
        })
        // ---- a person decides when the agents cannot -----------------------------------------
        .state("escalate", StateDecl::new().to(["decide"]).uses("ask", 1), |ctx| {
            let q = format!("Round {} did not pass: {}. Accept anyway?", num(ctx, "round"), field(ctx, "verdicts", json!([])));
            let patience = ctx.input["patience"].as_f64().unwrap_or(3600.0);
            Ok(ctx.emit([call("ask", json!({"question": q, "schema": {"type": "boolean"}})), timer(patience)], "decision", "decide")?)
        })
        .state("decide", StateDecl::new().to(["report", "rejected"]), |ctx| {
            let d = ctx.promises("decision");
            let answer = d.effects();
            if answer.all_resolved() {
                let accepted = answer[0].ok() && answer[0].value == json!(true);
                let cond = if answer[0].ok() { first(&answer) } else { all(&answer) };
                return Ok(ctx.join(&cond, if accepted { "report" } else { "rejected" })?);
            }
            if d.timers().all_resolved() {
                return Ok(ctx.join(&all(d.timers()), "rejected")?);
            }
            Ok(ctx.pending())
        })
        // ---- the ends ------------------------------------------------------------------------
        .state("report", StateDecl::new().to([FINISH]), |ctx| {
            Ok(ctx.finish(json!({"rounds": num(ctx, "round"), "items": field(ctx, "items", json!([])),
                                 "verdicts": field(ctx, "verdicts", json!([])), "stopped": field(ctx, "stopped", json!(false))}))?)
        })
        .state("rejected", StateDecl::new().to([FAIL]), |ctx| {
            Ok(ctx.fail(json!({"rounds": num(ctx, "round"), "verdicts": field(ctx, "verdicts", json!([]))}))?)
        })
}

/// A worker serving the showcase's agents and its fake effects, played from `script`.
pub fn worker(url: &str, script: &fakes::Script) -> Worker {
    let mut w = Worker::new(url).agent(board()).agent(reviewer()).poll_wait(2.0);
    for e in fakes::all(script) {
        w = w.effect(e);
    }
    w
}
