// The SDK in one agent graph (the same agents as examples/python/showcase.py, with the same
// canonical definitions): async effects with a deadline, state branches chosen from what came
// back, child agents spawned and joined, a loop that goes around again, a person asked when the
// agents cannot decide, and messages that change the plan while it runs.
//
//     collect ──emit fetches + deadline──▶ gather
//     gather   quorum of answers        ──join──▶ review
//              deadline, some answers   ──join──▶ review       (partial)
//              nothing usable           ──join──▶ escalate
//              a "stop" message         ──cancel what runs──▶ report
//     review   ──spawn one Reviewer per answer──▶ tally
//     tally    every reviewer ended     ──join──▶ report       (all passed)
//                                       ──join──▶ collect      (some to revise: another round)
//                                       ──join──▶ escalate     (rounds used up)
//     escalate ──emit human:ask + timer──▶ decide
//     decide   answered ──▶ report or rejected;  no answer in time ──▶ rejected
//
//     Reviewer (child): scores its item (an effect), then passes it, sends it back, or fails.
//
// Every arrow is one durable transition; every wait is `pending` until an event (a resolution, a
// timer, a message, a child's end) wakes the state again.
//
//   entelia-engine serve --port 8080 --data-dir .entelia &
//   node examples/typescript/showcase.ts --url http://127.0.0.1:8080
import {
  agentRef, All, Any, Client, type Context, type Cond, defineAgent, effectRef, FAIL, FINISH, First, Quorum, state, timer, Worker,
} from "../../sdk/typescript/src/index.ts";
import * as fakes from "./fakes.ts";

const score = effectRef("demo:score", "*");

export const Reviewer = defineAgent({
  name: "demo:reviewer",
  version: "0.0.1",
  description: "Scores one item: passes it (score at least the bar), sends it back, or fails.",
  imports: { score },
  start: "ask",
  states: {
    ask: state({ to: ["judge"], uses: { score: 1 } }, (ctx) =>
      ctx.emit(score({ item: ctx.input.item, round: ctx.input.round }), { label: "score", to: "judge" })),
    judge: state({ to: [FINISH, FAIL] }, (ctx) => {
      const s = ctx.promises("score");
      if (!s.allResolved) return ctx.pending();
      if (!s.at(0).ok) return ctx.fail({ item: ctx.input.item, error: s.at(0).error });
      const verdict = s.at(0).value >= ctx.input.bar ? "pass" : "revise";
      return ctx.finish({ item: ctx.input.item, score: s.at(0).value, verdict });
    }),
  },
});

const fetch = effectRef("demo:fetch", "*");
const reviewer = agentRef("demo:reviewer", "*");
const ask = effectRef("human:ask", "*");

/** Join `cond` and go `to`, keeping the sources that answered ok among what it takes. */
function take(ctx: Context, cond: Cond, to: string) {
  const taken = ctx.promises("fetch", ctx.evaluate(cond)[1]);
  ctx.data.items = [...taken.effects.ok()].map((p) => p.value.source);
  return ctx.join(cond, { to });
}

export const Board = defineAgent({
  name: "demo:board",
  version: "0.0.1",
  description: "Collects answers from sources, has each reviewed by a child agent, and decides.",
  imports: { fetch, reviewer, ask },
  start: "collect",
  states: {
    // ---- async effects, bounded by a timer ---------------------------------------------------
    collect: state({ to: ["gather"], uses: { fetch: 8 } }, (ctx) => {
      const d = ctx.data;
      d.round = (d.round ?? 0) + 1;
      d.since = ctx.step; // this round's promises: created from this step on
      const calls = ctx.input.sources.map((s: string) => fetch({ source: s, attempt: d.round }));
      return ctx.emit([...calls, timer(ctx.input.deadline ?? 30)], { label: "fetch", to: "gather" });
    }),

    // ---- branching on what came back ---------------------------------------------------------
    gather: state({ to: ["review", "escalate", "report"] }, (ctx) => {
      const now = ctx.promises("fetch").since(ctx.data.since);
      const answers = now.effects.unjoined();
      const deadline = now.timers;
      if (ctx.messages.some((m) => m.body === "stop")) { // a person changed the plan
        const running = answers.items.filter((p) => !p.resolved).map((p) => p.id);
        ctx.data.stopped = true;
        if (running.length) return ctx.cancel(ctx.promises("fetch", running), { to: "report", consume: ctx.messages as { id: string }[] });
        return ctx.go("report", { consume: ctx.messages as { id: string }[] });
      }
      const need = ctx.input.quorum ?? ctx.input.sources.length;
      if (ctx.joinable(Quorum(need, answers))) return take(ctx, Quorum(need, answers), "review");
      if (deadline.allResolved) { // out of time: go on with what answered, if anything did
        const usable = answers.items.filter((p) => p.ok);
        return take(ctx, All(deadline).or(Any(answers)), usable.length ? "review" : "escalate");
      }
      if (answers.allResolved && answers.okCount === 0) return take(ctx, All(answers), "escalate");
      return ctx.pending();
    }),

    // ---- agents as workers: spawn, then join their ends --------------------------------------
    review: state({ to: ["tally"], uses: { reviewer: 8 } }, (ctx) => {
      const bar = ctx.input.bar ?? 50;
      const kids = ctx.data.items.map((i: string) => reviewer({ item: i, round: ctx.data.round, bar }));
      return ctx.spawn(kids, { label: `review-${ctx.data.round}`, to: "tally" });
    }),

    tally: state({ to: ["report", "collect", "escalate"] }, (ctx) => {
      const reviews = ctx.promises(`review-${ctx.data.round}`);
      if (!ctx.joinable(All(reviews))) return ctx.pending(); // runs again as each reviewer ends
      const verdicts = reviews.items.map((r) => (r.ok ? r.value.verdict : "failed"));
      const items: string[] = ctx.data.items;
      (ctx.data.verdicts ??= []).push(Object.fromEntries(items.map((item, i) => [item, verdicts[i]])));
      if (verdicts.every((v) => v === "pass")) return ctx.join(All(reviews), { to: "report" });
      if (ctx.data.round < (ctx.input.rounds ?? 2)) return ctx.join(All(reviews), { to: "collect" }); // a loop: another round, new children
      return ctx.join(All(reviews), { to: "escalate" });
    }),

    // ---- a person decides when the agents cannot ---------------------------------------------
    escalate: state({ to: ["decide"], uses: { ask: 1 } }, (ctx) => {
      const q = `Round ${ctx.data.round} did not pass: ${JSON.stringify(ctx.data.verdicts ?? [])}. Accept anyway?`;
      return ctx.emit([ask({ question: q, schema: { type: "boolean" } }), timer(ctx.input.patience ?? 3600)], { label: "decision", to: "decide" });
    }),

    decide: state({ to: ["report", "rejected"] }, (ctx) => {
      const d = ctx.promises("decision");
      const answer = d.effects;
      if (answer.allResolved) {
        const accepted = answer.at(0).ok && answer.at(0).value === true;
        return ctx.join(answer.at(0).ok ? First(answer) : All(answer), { to: accepted ? "report" : "rejected" });
      }
      if (d.timers.allResolved) return ctx.join(All(d.timers), { to: "rejected" });
      return ctx.pending();
    }),

    // ---- the ends ----------------------------------------------------------------------------
    report: state({ to: [FINISH] }, (ctx) => {
      const d = ctx.data;
      return ctx.finish({ rounds: d.round, items: d.items ?? [], verdicts: d.verdicts ?? [], stopped: d.stopped ?? false });
    }),

    rejected: state({ to: [FAIL] }, (ctx) => ctx.fail({ rounds: ctx.data.round, verdicts: ctx.data.verdicts ?? [] })),
  },
});

export const AGENTS = [Board, Reviewer];

/** A worker serving the showcase's agents and its fake effects. */
export function worker(url: string): Worker {
  return new Worker({ url, agents: AGENTS, effects: fakes.ALL, pollWait: 2 });
}

if (import.meta.main) {
  const at = process.argv.indexOf("--url");
  const url = at > 0 ? process.argv[at + 1] : "http://127.0.0.1:8080";
  fakes.SCRIPT.set(fakes.key("score", "beta", 1), "value:20"); // beta is sent back in round 1...
  fakes.SCRIPT.set(fakes.key("score", "beta", 2), "value:80"); // ...and passes in round 2
  const w = worker(url);
  await w.start();
  w.serve();
  try {
    const client = new Client(url);
    const { run } = await client.start("demo:board", { sources: ["alpha", "beta", "gamma"], bar: 50 });
    const row = await client.wait(run, 60);
    console.log(row.status, JSON.stringify(row.result ?? row.attention));
  } finally {
    await w.stop(5);
  }
}
