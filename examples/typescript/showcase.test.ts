// The showcase graph on an engine, path by path (as examples/python/tests/test_showcase.py): a
// revision loop that spawns new reviewers, a person who accepts or rejects when the rounds run out,
// and a message that stops the run. Skipped without an engine binary.
//   node --test examples/typescript/showcase.test.ts
import { strict as assert } from "node:assert";
import { spawn, type ChildProcess } from "node:child_process";
import { existsSync, mkdtempSync, rmSync } from "node:fs";
import { createServer } from "node:net";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { after, before, beforeEach, describe, test } from "node:test";
import { Client, type Worker } from "../../sdk/typescript/src/index.ts";
import * as fakes from "./fakes.ts";
import { Board, Reviewer, worker } from "./showcase.ts";

const SOURCES = ["alpha", "beta", "gamma"]; // scores (length × 10): 50, 40, 50 against a bar of 50

const root = resolve(import.meta.dirname, "../..");
const binary = process.env.ENTELIA_ENGINE_BIN || joinIfExists(root, "target/debug/entelia-engine");

function joinIfExists(...parts: string[]): string | null {
  const p = join(...parts);
  return existsSync(p) ? p : null;
}

async function freePort(): Promise<number> {
  return new Promise((r) => {
    const s = createServer().listen(0, "127.0.0.1", () => {
      const port = (s.address() as { port: number }).port;
      s.close(() => r(port));
    });
  });
}

test("the definitions are the Python showcase's", () => {
  assert.equal(Reviewer.canonical(), JSON.stringify({
    description: "Scores one item: passes it (score at least the bar), sends it back, or fails.",
    imports: { score: { effect: "demo:score", range: "*" } }, input_schema: null, kind: "agent", name: "demo:reviewer", start: "ask",
    states: { ask: { to: ["judge"], uses: { score: 1 } }, judge: { to: ["finish", "fail"], uses: {} } }, version: "0.0.1", workspace: "none",
  }));
  assert.equal(Board.canonical(), JSON.stringify({
    description: "Collects answers from sources, has each reviewed by a child agent, and decides.",
    imports: { ask: { effect: "human:ask", range: "*" }, fetch: { effect: "demo:fetch", range: "*" }, reviewer: { agent: "demo:reviewer", range: "*" } },
    input_schema: null, kind: "agent", name: "demo:board", start: "collect",
    states: {
      collect: { to: ["gather"], uses: { fetch: 8 } }, decide: { to: ["report", "rejected"], uses: {} }, escalate: { to: ["decide"], uses: { ask: 1 } },
      gather: { to: ["review", "escalate", "report"], uses: {} }, rejected: { to: ["fail"], uses: {} }, report: { to: ["finish"], uses: {} },
      review: { to: ["tally"], uses: { reviewer: 8 } }, tally: { to: ["report", "collect", "escalate"], uses: {} },
    },
    version: "0.0.1", workspace: "none",
  }));
});

describe("on an engine", { skip: binary ? false : "no entelia-engine binary (build it, or set ENTELIA_ENGINE_BIN)" }, () => {
  let engine: ChildProcess | null = null;
  let folder = "";
  let client: Client;
  let served: Worker;

  before(async () => {
    const port = await freePort();
    const url = `http://127.0.0.1:${port}`;
    folder = mkdtempSync(join(tmpdir(), "entelia-showcase-ts-"));
    // short leases: a cancel reaches a running effect on the next heartbeat, in a second
    const env = { ...process.env, ENTELIA_BEAT_TTL: "3", ENTELIA_STEP_TTL: "5", ENTELIA_INVOCATION_TTL: "6" };
    engine = spawn(binary!, ["serve", "--port", String(port), "--data-dir", folder], { stdio: "ignore", env });
    client = new Client(url);
    for (let i = 0; ; i++) {
      try {
        await client.health();
        break;
      } catch {
        if (i > 400) throw new Error("the engine did not start");
        await new Promise((r) => setTimeout(r, 50));
      }
    }
    served = worker(url);
    await served.start();
    served.serve();
  });

  after(async () => {
    fakes.reset();
    await served?.stop(5);
    engine?.kill();
    if (folder) rmSync(folder, { recursive: true, force: true });
  });

  beforeEach(() => fakes.reset());

  /** (from, action, to) of every commit of the run's root agent, in order. */
  async function committed(run: string): Promise<[string, string, string][]> {
    const out: [string, string, string][] = [];
    for (let cursor = 0; ;) {
      const page = await client.steps(run, cursor, 500);
      for (const e of page.items) {
        if (e.kind === "step.committed" && e.detail.agent === run) out.push([e.detail.from, e.detail.action, e.detail.to]);
      }
      if (!page.next) return out;
      cursor = Number(page.next);
    }
  }

  async function until(check: () => Promise<boolean>, timeout = 30): Promise<void> {
    const deadline = Date.now() + timeout * 1000;
    while (!(await check())) {
      if (Date.now() > deadline) throw new Error("the condition was not reached");
      await new Promise((r) => setTimeout(r, 100));
    }
  }

  async function result(run: string): Promise<any> {
    const row = await client.wait(run, 60);
    assert.equal(row.status, "done", `${run} is ${row.status}: ${JSON.stringify(row.result)} ${JSON.stringify(row.attention)}`);
    return row.result;
  }

  test("a revision goes around again with new reviewers", async () => {
    fakes.SCRIPT.set(fakes.key("score", "beta", 2), "value:80"); // beta fails the bar in round 1, passes in round 2
    const { run } = await client.start("demo:board", { sources: SOURCES }, { run: "ts-sc1" });
    const out = await result(run);
    assert.equal(out.rounds, 2);
    assert.deepEqual(out.verdicts, [{ alpha: "pass", beta: "revise", gamma: "pass" }, { alpha: "pass", beta: "pass", gamma: "pass" }]);
    const steps = await committed(run);
    assert.ok(steps.some(([f, a, t]) => f === "tally" && a === "join" && t === "collect"), "the loop"); // the loop
    assert.deepEqual(steps.filter(([, a]) => a === "spawn"), [["review", "spawn", "tally"], ["review", "spawn", "tally"]]);
    const kids = (await client.run(run)).agents.filter((a: any) => a.parent === run);
    assert.equal(kids.length, 6); // three reviewers per round
    assert.deepEqual([...new Set(kids.map((a: any) => a.how))], ["finish"]);
  });

  for (const [accept, status] of [[true, "done"], [false, "failed"]] as const) {
    test(`a person decides when the rounds run out (${accept ? "accepts" : "rejects"})`, async () => {
      // beta never reaches the bar: two rounds, then a person
      const { run } = await client.start("demo:board", { sources: SOURCES, rounds: 2 }, { run: `ts-sc3-${accept}` });
      const row = await client.wait(run, 60);
      assert.equal(row.status, "attention");
      const [task] = (await client.tasks()).items.filter((t: any) => t.run === run);
      assert.ok(task.question.startsWith("Round 2 did not pass"), task.question);
      await client.answer(run, task.id, accept);
      const end = await client.wait(run, 60, []);
      assert.equal(end.status, status);
      if (accept) assert.equal(end.result.rounds, 2);
    });
  }

  test("a message stops the run and cancels what runs", async () => {
    for (const s of SOURCES) fakes.SCRIPT.set(fakes.key("fetch", s, 1), `gate:${s}`);
    const { run } = await client.start("demo:board", { sources: SOURCES }, { run: "ts-sc4" });
    await until(async () => (await committed(run)).some(([f, a, t]) => f === "collect" && a === "emit" && t === "gather"));
    await client.send(run, "stop");
    const out = await result(run);
    assert.equal(out.stopped, true);
    assert.deepEqual(out.items, []);
    assert.ok((await committed(run)).some(([f, a, t]) => f === "gather" && a === "cancel" && t === "report"));
  });
});
