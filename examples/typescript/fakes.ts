// Controllable effects for the showcase and its tests (the same as examples/python/fakes.py): each
// call's outcome comes from a script the test (or the showcase's `main`) sets, and a slow call
// waits on a gate the test opens, never on a sleep.
//
//   SCRIPT.set(key("fetch", "b", 1), "fail");        // source b fails on its first attempt
//   SCRIPT.set(key("fetch", "c", 1), "gate:c");      // source c waits until openGate("c"), then ok
//   SCRIPT.set(key("fetch", "d", 1), "gate:d:fail"); // waits, then fails
//   SCRIPT.set(key("score", "e", 1), "value:20");    // returns 20
//
// A gated call stops early when the agent cancels it (the engine says so on the next heartbeat).
import { defineEffect, type EffectContext, EffectError } from "../../sdk/typescript/src/index.ts";

export const SCRIPT = new Map<string, string>();
export const CALLS: [string, string, number][] = [];
const gates = new Map<string, { open: boolean }>();

export const key = (kind: string, name: string, attempt: number): string => `${kind}/${name}/${attempt}`;

function gate(name: string): { open: boolean } {
  if (!gates.has(name)) gates.set(name, { open: false });
  return gates.get(name)!;
}

export function openGate(name: string): void {
  gate(name).open = true;
}

export function reset(): void {
  SCRIPT.clear();
  CALLS.length = 0;
  for (const g of gates.values()) g.open = true; // release anything still waiting from an earlier run
  gates.clear();
}

async function play(ctx: EffectContext, kind: string, name: string, attempt: number, value: unknown): Promise<unknown> {
  CALLS.push([kind, name, attempt]);
  let how = SCRIPT.get(key(kind, name, attempt)) ?? "ok";
  if (how.startsWith("gate:")) { // "gate:NAME" (then ok) or "gate:NAME:fail"
    const [, gateName, then] = how.split(":");
    const g = gate(gateName);
    while (!g.open) {
      if (ctx.cancelled) throw new EffectError(`${kind} ${name} was cancelled`, "cancelled");
      await new Promise((r) => setTimeout(r, 50));
    }
    how = then ?? "ok";
  }
  if (how.startsWith("value:")) return JSON.parse(how.slice(6)); // a scripted result: "value:42"
  if (how === "fail") throw new EffectError(`${kind} ${name} failed (attempt ${attempt})`, "unavailable", { key: name });
  return value;
}

export const fetch = defineEffect({
  name: "demo:fetch", version: "1.0.0", policy: "idempotent",
  description: "Fetch one source (scripted: ok, fail, or gated).",
  inputSchema: { properties: { source: { title: "Source", type: "string" }, attempt: { default: 1, title: "Attempt", type: "integer" } },
    required: ["source"], type: "object" },
  outputSchema: { additionalProperties: true, type: "object" },
  handler: ({ source, attempt = 1 }, ctx) =>
    play(ctx, "fetch", source, attempt, { source, attempt, value: String(source).length * 10 }),
});

export const score = defineEffect({
  name: "demo:score", version: "1.0.0", policy: "read_only",
  description: "Score an item from 0 to 100 (scripted; the default is the item's length × 10).",
  inputSchema: { properties: { item: { title: "Item", type: "string" }, round: { default: 1, title: "Round", type: "integer" } },
    required: ["item"], type: "object" },
  outputSchema: { type: "integer" },
  handler: ({ item, round = 1 }, ctx) => play(ctx, "score", item, round, Math.min(100, String(item).length * 10)),
});

export const ALL = [fetch, score];
