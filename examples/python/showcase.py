"""The SDK in one agent graph: async effects with a deadline, state branches chosen from what came
back, child agents spawned and joined, a loop that goes around again, a person asked when the
agents cannot decide, and messages that change the plan while it runs.

    collect ──emit fetches + deadline──▶ gather
    gather   quorum of answers        ──join──▶ review
             deadline, some answers   ──join──▶ review       (partial)
             nothing usable           ──join──▶ escalate
             a "stop" message         ──cancel what runs──▶ report
    review   ──spawn one Reviewer per answer──▶ tally
    tally    every reviewer ended     ──join──▶ report       (all passed)
                                      ──join──▶ collect      (some to revise: another round)
                                      ──join──▶ escalate     (rounds used up)
    escalate ──emit human:ask + timer──▶ decide
    decide   answered ──▶ report or rejected;  no answer in time ──▶ rejected

    Reviewer (child): scores its item (an effect), then passes it, sends it back, or fails.

Every arrow is one durable transition; every wait is `pending` until an event (a resolution, a
timer, a message, a child's end) wakes the state again.

    python examples/python/showcase.py
"""

from __future__ import annotations

import asyncio
import sys

from entelia import FAIL, FINISH, Agent, All, Any, First, Quorum, Runtime, agent_ref, effect_ref, state, timer

try:
    from . import fakes
except ImportError:  # run as a script
    import fakes  # type: ignore[no-redef]


class Reviewer(Agent):
    """Scores one item: passes it (score at least the bar), sends it back, or fails."""

    name = "demo:reviewer"
    version = "0.0.1"
    score = effect_ref("demo:score", "*")

    @state(start=True, to=["judge"], uses={score: 1})
    def ask(self, ctx):
        return ctx.emit(self.score(item=ctx.input["item"], round=ctx.input["round"]), label="score", to="judge")

    @state(to=[FINISH, FAIL])
    def judge(self, ctx):
        s = ctx.promises("score")
        if not s.all_resolved:
            return ctx.pending()
        if not s[0].ok:
            return ctx.fail({"item": ctx.input["item"], "error": s[0].error})
        verdict = "pass" if s[0].value >= ctx.input["bar"] else "revise"
        return ctx.finish({"item": ctx.input["item"], "score": s[0].value, "verdict": verdict})


class Board(Agent):
    """Collects answers from sources, has each reviewed by a child agent, and decides."""

    name = "demo:board"
    version = "0.0.1"
    fetch = effect_ref("demo:fetch", "*")
    reviewer = agent_ref("demo:reviewer", "*")
    ask = effect_ref("human:ask", "*")

    # ---- async effects, bounded by a timer ---------------------------------------------------
    @state(start=True, to=["gather"], uses={fetch: 8})
    def collect(self, ctx):
        d = ctx.data
        d.setdefault("round", 0)
        d["round"] += 1
        d["since"] = ctx.step  # this round's promises: created from this step on
        calls = [self.fetch(source=s, attempt=d["round"]) for s in ctx.input["sources"]]
        return ctx.emit([*calls, timer(ctx.input.get("deadline", 30))], label="fetch", to="gather")

    # ---- branching on what came back ---------------------------------------------------------
    @state(to=["review", "escalate", "report"])
    def gather(self, ctx):
        this = ctx.promises("fetch").since(ctx.data["since"])
        answers, deadline = this.effects.unjoined(), this.timers
        if any(m["body"] == "stop" for m in ctx.messages):  # a person changed the plan
            running = [p.id for p in answers if not p.resolved]
            ctx.data["stopped"] = True
            if running:
                return ctx.cancel(ctx.promises("fetch", ids=running), to="report", consume=ctx.messages)
            return ctx.go("report", consume=ctx.messages)
        need = ctx.input.get("quorum", len(ctx.input["sources"]))
        if ctx.joinable(Quorum(need, answers)):
            return self._take(ctx, Quorum(need, answers), "review")
        if deadline.all_resolved:  # out of time: go on with what answered, if anything did
            cond = All(deadline) | Any(answers)
            usable = [p for p in answers if p.ok]
            return self._take(ctx, cond, "review" if usable else "escalate")
        if answers.all_resolved and answers.ok_count == 0:
            return self._take(ctx, All(answers), "escalate")
        return ctx.pending()

    def _take(self, ctx, cond, to):
        taken = ctx.promises("fetch", ids=ctx.evaluate(cond)[1])
        ctx.data["items"] = [p.value["source"] for p in taken.effects.ok()]
        return ctx.join(cond, to=to)

    # ---- agents as workers: spawn, then join their ends --------------------------------------
    @state(to=["tally"], uses={reviewer: 8})
    def review(self, ctx):
        bar = ctx.input.get("bar", 50)
        kids = [self.reviewer(item=i, round=ctx.data["round"], bar=bar) for i in ctx.data["items"]]
        return ctx.spawn(kids, label=f"review-{ctx.data['round']}", to="tally")

    @state(to=["report", "collect", "escalate"])
    def tally(self, ctx):
        reviews = ctx.promises(f"review-{ctx.data['round']}")
        if not ctx.joinable(All(reviews)):
            return ctx.pending()  # runs again as each reviewer ends
        verdicts = [r.value["verdict"] if r.ok else "failed" for r in reviews]
        ctx.data.setdefault("verdicts", []).append(dict(zip(ctx.data["items"], verdicts)))
        if all(v == "pass" for v in verdicts):
            return ctx.join(All(reviews), to="report")
        if ctx.data["round"] < ctx.input.get("rounds", 2):
            return ctx.join(All(reviews), to="collect")  # a loop: another round, new children
        return ctx.join(All(reviews), to="escalate")

    # ---- a person decides when the agents cannot ---------------------------------------------
    @state(to=["decide"], uses={ask: 1})
    def escalate(self, ctx):
        q = f"Round {ctx.data['round']} did not pass: {ctx.data.get('verdicts', [])}. Accept anyway?"
        return ctx.emit([self.ask(question=q, schema={"type": "boolean"}), timer(ctx.input.get("patience", 3600))],
                        label="decision", to="decide")  # fmt: skip

    @state(to=["report", "rejected"])
    def decide(self, ctx):
        d = ctx.promises("decision")
        answer = d.effects
        if answer.all_resolved:
            accepted = answer[0].ok and answer[0].value is True
            return ctx.join(First(answer) if answer[0].ok else All(answer), to="report" if accepted else "rejected")
        if d.timers.all_resolved:
            return ctx.join(All(d.timers), to="rejected")
        return ctx.pending()

    # ---- the ends ----------------------------------------------------------------------------
    @state(to=[FINISH])
    def report(self, ctx):
        d = ctx.data
        return ctx.finish({"rounds": d["round"], "items": d.get("items", []), "verdicts": d.get("verdicts", []),
                           "stopped": d.get("stopped", False)})  # fmt: skip

    @state(to=[FAIL])
    def rejected(self, ctx):
        return ctx.fail({"rounds": ctx.data["round"], "verdicts": ctx.data.get("verdicts", [])})


AGENTS = [Board, Reviewer]


async def main(folder: str = ".entelia-showcase") -> dict:
    fakes.SCRIPT[("score", "beta", 1)] = "value:20"  # beta is sent back in round 1...
    fakes.SCRIPT[("score", "beta", 2)] = "value:80"  # ...and passes in round 2
    async with Runtime(folder, agents=AGENTS, effects=fakes.ALL) as rt:
        run = await rt.start("demo:board", {"sources": ["alpha", "beta", "gamma"], "bar": 50})
        result = await rt.result(run, timeout=60)
        print(result)
        return result


if __name__ == "__main__":
    asyncio.run(main(*sys.argv[1:2]))
