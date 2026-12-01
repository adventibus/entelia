"""Reference scenarios (semantics plan step 05): agent:general on the reference runtime, with scripted providers.

Run: python3 reference/scenarios/scenarios.py   (after building reference/runtime/kernel with `lake build`)
"""
import json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, "..", "runtime", "driver"), os.path.join(HERE, "..", "providers"),
                os.path.join(HERE, "..", "programs", "agent-general")]

from engine import Engine                     # noqa: E402
from providers import ScriptedLLM, Workspace, Shell   # noqa: E402
from agent_general import agent, CONFIG_SCHEMA             # noqa: E402

FILES = {"AGENTS.md": "Use cargo for tests.",
         ".agents/skills/code-review/SKILL.md": "# Review code carefully\nCheck tests first.",
         ".agents/skills/docs/SKILL.md": "# Write docs\nKeep it short.",
         ".agents/MEMORY.md": "The user prefers small diffs."}


def last_user(msgs):
    us = [m["content"] for m in msgs if m["role"] == "user" and not m["content"].startswith("[steer]")]
    return us[-1] if us else ""


def tool_results_since_last_user(msgs):
    out = []
    for m in reversed(msgs):
        if m["role"] == "user" and not m["content"].startswith("[steer]"):
            break
        if m["role"] == "tool":
            out.append(m)
    return out


def llm_script(args, i):
    if "compact" in args:
        return {"summary": "earlier work"}
    if "goal_eval" in args:
        return {"satisfied": args["last"] == "step 3"}
    msgs = args["messages"]
    if msgs and msgs[0]["content"] == "Review the implementation":          # the subagent
        if tool_results_since_last_user(msgs):
            return {"content": "Review: LGTM"}
        return {"tool_calls": [{"id": "s1", "name": "shell", "arguments": {"command": "git diff"}}]}
    lu = last_user(msgs)
    if lu == "Fix the failing test":
        if not tool_results_since_last_user(msgs):
            return {"tool_calls": [
                {"id": "c1", "name": "load_skill", "arguments": {"name": "code-review"}},
                {"id": "c2", "name": "shell", "arguments": {"command": "cargo test"}},
                {"id": "c3", "name": "delegate", "arguments": {"task": "Review the implementation"}}]}
        steer = [m["content"] for m in msgs if m["content"] and str(m["content"]).startswith("[steer]")]
        return {"content": f"Fixed. loaded={args['loaded']} steer={steer}"}
    if lu == "Also update docs":
        return {"content": "Docs updated"}
    if lu == "Delete the build cache":
        if not tool_results_since_last_user(msgs):
            return {"tool_calls": [{"id": "d1", "name": "shell", "arguments": {"command": "rm -rf target"}}]}
        return {"content": "deleted"}
    if lu == "continue the goal" or lu == "Reach the goal":
        return {"content": f"step {args['turn']}"}
    if lu.startswith("long chat"):
        return {"content": "noted"}
    if lu == "Mixed batch":
        if not tool_results_since_last_user(msgs):
            return {"tool_calls": [{"id": "m1", "name": "load_skill", "arguments": {"name": "docs"}},
                                   {"id": "m2", "name": "http", "arguments": {"url": "https://example.test"}},
                                   {"id": "m3", "name": "shell", "arguments": {"command": "long job"}}]}
        return {"content": "mixed done"}
    if lu == "Run the long job":
        if not tool_results_since_last_user(msgs):
            return {"tool_calls": [{"id": "l1", "name": "shell", "arguments": {"command": "long job"}}]}
        return {"content": "long job result seen"}
    return {"content": f"ok: {lu}"}


def registry(llm, ws, shell):
    links = {"llm": "llm:generate", "workspace_read": "workspace:read", "workspace_list": "workspace:list",
             "shell": "shell:exec", "subagent": "agent:general.sub"}
    return {
        "agent:general": {"kind": "agent", "program": agent, "links": links, "slots": {i: 1 for i in links}, "config": {"mode": "conversational"},
                          "schema": CONFIG_SCHEMA},
        "agent:general.sub": {"kind": "agent", "program": agent, "links": links, "slots": {i: 1 for i in links}, "config": {"mode": "one_shot"},
                              "schema": CONFIG_SCHEMA},
        "llm:generate": {"kind": "native", "provider": llm},
        "workspace:read": {"kind": "native", "provider": ws.read},
        "workspace:list": {"kind": "native", "provider": ws.list},
        "shell:exec": {"kind": "native", "provider": shell},
    }


class User:
    """A scripted user: approves approval requests (by their digest), reads replies, consumes its results. With
    `hold_approvals`, it leaves approval requests unanswered (queued or held)."""
    def __init__(self, approve=True, hold_approvals=False):
        self.approve, self.seen, self.results, self.approvals = approve, [], [], []
        self.hold = hold_approvals

    def step(self, eng, n, u):
        box = u["box"]
        for ev in box["inbox"]:
            if ev["kind"] == "message" and self.hold and ev["ref"] is not None:
                continue
            if ev["kind"] == "message":
                assert eng.k.call({"cmd": "admit", "at": {"user": n}, "event": ev["id"]})
                body = json.loads(ev["body"]) if ev["body"] else {}
                self.seen.append(body)
                if ev["ref"] is not None and body.get("type") == "approval.request":
                    self.approvals.append(body)
                    eng.user_req(n, {"op": "resolve", "ref": ev["ref"], "outcome": "ok",
                                     "value": json.dumps({"approved": self.approve, "digest": body["digest"]},
                                                         sort_keys=True, separators=(",", ":"))})
                return True
        for ref, st in box["pout"]:
            if "ready" in st:
                self.results.append((ref["n"], st["ready"]["outcome"], st["ready"]["value"]))
                assert eng.user_req(n, {"op": "consume", "ref": ref})
                return True
        return False


def ask(eng, n, agent_id, body):
    assert eng.user_req(n, {"op": "ask", "to": {"exec": agent_id}, "body": json.dumps(body)})


def send(eng, n, agent_id, body):
    assert eng.user_req(n, {"op": "send", "to": {"exec": agent_id}, "body": json.dumps(body)})


def all_closed(eng):
    st = eng.dump()
    open_ = [(e["id"], e["box"]) for e in st["execs"] if e["box"] and (e["box"]["pout"] or e["box"]["pin"])]
    open_ += [(u["user"], u["box"]) for u in st["users"] if u["box"]["pout"] or u["box"]["pin"]]
    return open_


# ------------------------------------------------------------------ scenario A: the reference trace (§18)
def scenario_trace(crash_at=None):
    llm, ws, shell = ScriptedLLM(llm_script), Workspace(FILES), Shell("sandbox", {"cargo test": {"stdout": "ok"}})
    eng = Engine(registry(llm, ws, shell))
    user = User()
    eng.join(0, user)
    ag = eng.create(0, "agent:general", None, caps=[], binds=eng.registry["agent:general"]["links"], scope=list(eng.registry))
    eng.run()                                                        # 1–3: bootstrap, context, idle
    st, d = eng.ctx[json.dumps(ag, sort_keys=True, separators=(",", ":"))]
    assert st == "idle" and [s["name"] for s in d["context"]["skills"]] == ["code-review", "docs"]
    ask(eng, 0, ag, {"type": "user.message", "text": "Fix the failing test"})   # 4
    steps = 0
    steered = queued = False
    while eng.step():                                                # 5–16, with a steer and a new message
        steps += 1
        xk = json.dumps(ag, sort_keys=True, separators=(",", ":"))
        s = eng.ctx[xk][0]
        if s == "tools" and not steered:
            send(eng, 0, ag, {"type": "user.steer", "text": "prefer small changes"}); steered = True
        if steered and not queued and any(l[0] == "native-end" and l[1] == "shell:exec" for l in eng.log):
            ask(eng, 0, ag, {"type": "user.message", "text": "Also update docs"}); queued = True
        if crash_at is not None and steps == crash_at:
            eng.crash()                                              # 9–10: crash and recovery
    send(eng, 0, ag, {"type": "user.command", "command": {"kind": "exit"}})
    eng.run()
    eng.trace_steps = steps
    return eng, user, llm, shell, ag


def check_trace(eng, user, llm, shell, ag):
    replies = [v for _, o, v in user.results if o == "ok" and v and "reply" in v]
    assert any("Fixed." in json.loads(r)["reply"] for r in replies), user.results
    assert any(json.loads(r)["reply"] == "Docs updated" for r in replies), user.results
    final = [json.loads(r)["reply"] for r in replies if "Fixed." in json.loads(r)["reply"]][0]
    assert "code-review" in final and "prefer small changes" in final, final        # skill and steer injected
    assert all(c.get("memory") == "The user prefers small diffs." for c in llm.calls if "messages" in c)   # memory
    assert len(user.approvals) == 2                                  # cargo test (root) and git diff (subagent)
    assert any(l[0] == "default-forward" for l in eng.log)           # the child's approval went up by default
    assert shell.ran.count("cargo test") == 1 and shell.ran.count("git diff") == 1
    sub = [l for l in eng.log if l[0] == "finish" and len(l[1]) == 2]
    assert sub and sub[0][2] == "ok"                                 # the subagent ended Ok (one_shot)
    assert not eng.refusals, eng.refusals
    assert all_closed(eng) == [], all_closed(eng)                    # every interaction resource closed
    root = [e for e in eng.dump()["execs"] if e["id"]["exec"] == ag][0]
    assert root["life"] == {"ended": "ok"}
    return final


# ------------------------------------------------------------------ scenario B: interrupt during a running tool
def scenario_interrupt():
    llm, ws = ScriptedLLM(llm_script), Workspace(FILES)
    shell = Shell("local", {}, hold=["long job"])
    eng = Engine(registry(llm, ws, shell))
    user = User()
    eng.join(0, user)
    ag = eng.create(0, "agent:general", None, caps=[], binds=eng.registry["agent:general"]["links"], scope=list(eng.registry))
    eng.run()
    ask(eng, 0, ag, {"type": "user.message", "text": "Run the long job"})
    eng.run()                                                        # approved, the shell runs, nothing completes
    xk = json.dumps(ag, sort_keys=True, separators=(",", ":"))
    assert eng.ctx[xk][0] == "tools"
    ask(eng, 0, ag, {"type": "user.message", "text": "Also update docs"})
    send(eng, 0, ag, {"type": "user.interrupt"})
    send(eng, 0, ag, {"type": "user.interrupt"})                     # repeated: merges
    eng.run()
    shells = [e for e in eng.dump()["execs"] if e["kind"] == "native" and e["life"] != "active"]
    assert any(e["life"] == {"ended": "cancelled"} for e in shells)  # the running shell was killed
    cancelled = [x for x in user.results if x[1] == "cancelled"]
    assert cancelled, user.results                                    # the interrupted turn resolved Cancelled
    replies = [json.loads(v)["reply"] for _, o, v in user.results if o == "ok" and v and "reply" in v]
    assert replies == ["Docs updated"], replies                       # the pending message ran next
    conv = eng.ctx[xk][1]["conversation"]
    calls = [c["id"] for m in conv if m["role"] == "assistant" and m.get("tool_calls") for c in m["tool_calls"]]
    answered = [m["id"] for m in conv if m["role"] == "tool"]
    assert sorted(calls) == sorted(answered)                         # history stays well-formed
    assert not eng.refusals, eng.refusals
    send(eng, 0, ag, {"type": "user.command", "command": {"kind": "exit"}})
    eng.run()
    assert all_closed(eng) == [], all_closed(eng)


# ------------------------------------------------------------------ scenario C: interrupt while an approval is pending
def scenario_withdraw():
    llm, ws, shell = ScriptedLLM(llm_script), Workspace(FILES), Shell("sandbox", {})
    eng = Engine(registry(llm, ws, shell))
    user = User(hold_approvals=True)                                 # the user never answers
    eng.join(0, user)
    ag = eng.create(0, "agent:general", None, caps=[], binds=eng.registry["agent:general"]["links"], scope=list(eng.registry))
    eng.run()
    ask(eng, 0, ag, {"type": "user.message", "text": "Delete the build cache"})
    eng.run()
    xk = json.dumps(ag, sort_keys=True, separators=(",", ":"))
    assert eng.ctx[xk][0] == "tools"
    ubox = eng.dump()["users"][0]["box"]
    assert any(ev["ref"] for ev in ubox["inbox"])                    # the approval question waits at the user
    send(eng, 0, ag, {"type": "user.interrupt"})
    eng.run()
    ubox = eng.dump()["users"][0]["box"]
    assert all(ev["ref"] is None for ev in ubox["inbox"])            # withdrawn: its EventRef stripped (M21)
    assert shell.ran == []                                           # nothing ran
    assert [x[1] for x in user.results] == ["cancelled"]             # the turn resolved Cancelled
    send(eng, 0, ag, {"type": "user.command", "command": {"kind": "exit"}})
    eng.run()
    assert all_closed(eng) == [] and not eng.refusals


# ------------------------------------------------------------------ scenario D: goal continuation, compaction, commands
def scenario_goal_and_compaction():
    llm, ws, shell = ScriptedLLM(llm_script), Workspace(FILES), Shell("sandbox", {})
    reg = registry(llm, ws, shell)
    reg["agent:general"]["config"] = {"mode": "conversational", "compact_at": 2, "max_continuations": 5,
                                      "command_senders": {"clear": ["user"]}}
    eng = Engine(reg)
    user = User()
    eng.join(0, user)
    ag = eng.create(0, "agent:general", None, caps=[], binds=eng.registry["agent:general"]["links"], scope=list(eng.registry))
    eng.run()
    send(eng, 0, ag, {"type": "user.command", "command": {"kind": "set_goal", "objective": "three steps"}})
    ask(eng, 0, ag, {"type": "user.message", "text": "Reach the goal"})
    eng.run()
    xk = json.dumps(ag, sort_keys=True, separators=(",", ":"))
    d = eng.ctx[xk][1]
    g = d["goal"]
    assert g["active"] is False and d["last_result"] == "step 3"    # stopped because satisfied ...
    assert g["continuations"] < 5                                     # ... before the budget ran out
    assert d["usage"]["turns"] == 1 and d["turn_seq"] == g["continuations"]   # one user turn, then goal turns
    assert any("compact" in c for c in llm.calls)                    # the history was compacted through the LLM
    assert d["conversation"][0]["content"].startswith("[summary]")
    send(eng, 0, ag, {"type": "user.command", "command": {"kind": "exit"}})
    eng.run()
    assert all_closed(eng) == [] and not eng.refusals


# ------------------------------------------------------------------ scenario E: review counterexamples
def scenario_counterexamples():
    """A batch where some calls are collected and one still runs when the interrupt comes; a steer that carries an
    EventRef; a dynamically linked tool (`http`) the harness has no code for."""
    llm, ws = ScriptedLLM(llm_script), Workspace(FILES)
    shell = Shell("sandbox", {}, hold=["long job"])
    reg = registry(llm, ws, shell)
    reg["http:get"] = {"kind": "native", "provider": lambda args, view, env: [("end", "ok", {"status": 200})]}
    reg["agent:general"]["links"] = {**reg["agent:general"]["links"], "http": "http:get"}
    reg["agent:general"]["slots"] = {**reg["agent:general"]["slots"], "http": 1}
    eng = Engine(reg)
    user = User()
    eng.join(0, user)
    ag = eng.create(0, "agent:general", None, caps=[], binds=eng.registry["agent:general"]["links"], scope=list(eng.registry))
    eng.run()
    ask(eng, 0, ag, {"type": "user.message", "text": "Mixed batch"})
    eng.run()                                                        # skill and http collected; shell still running
    xk = json.dumps(ag, sort_keys=True, separators=(",", ":"))
    calls = eng.ctx[xk][1]["tool_batch"]["calls"]
    assert [c["phase"] for c in calls] == ["collected", "collected", "execution"], calls
    assert calls[1]["result"] == {"status": 200}                     # the dynamic tool ran through its binding
    ask(eng, 0, ag, {"type": "user.steer", "text": "hurry"})         # a steer that carries an EventRef
    send(eng, 0, ag, {"type": "user.interrupt"})
    eng.run()
    conv = eng.ctx[xk][1]["conversation"]
    tools = [(m["id"], m["content"]) for m in conv if m["role"] == "tool"]
    assert [t[0] for t in tools] == ["m1", "m2", "m3"], tools        # every call answered once, in call order
    assert tools[1][1] == {"status": 200} and tools[2][1] == {"error": "interrupted"}
    acks = [v for _, o, v in user.results if o == "ok" and v and "accepted" in v]
    assert acks, user.results                                        # the steer's EventRef was answered
    send(eng, 0, ag, {"type": "user.command", "command": {"kind": "exit"}})
    eng.run()
    assert all_closed(eng) == [] and not eng.refusals


# ------------------------------------------------------------------ scenario F: goal change, TERM, withdraw, interrupt rights
def run_until(eng, xk, state, limit=200):
    for _ in range(limit):
        if eng.ctx[xk][0] == state:
            return True
        if not eng.step():
            return False
    return False


def fresh(config=None):
    llm, ws, shell = ScriptedLLM(llm_script), Workspace(FILES), Shell("sandbox", {})
    reg = registry(llm, ws, shell)
    if config:
        reg["agent:general"]["config"] = {**reg["agent:general"]["config"], **config}
    eng = Engine(reg)
    user = User()
    eng.join(0, user)
    ag = eng.create(0, "agent:general", None, caps=[], binds=eng.registry["agent:general"]["links"], scope=list(eng.registry))
    eng.run()
    return eng, user, ag, json.dumps(ag, sort_keys=True, separators=(",", ":"))


def scenario_lifecycle_counterexamples():
    # 4.1: the goal changes while its evaluation is pending; no EffectRef is lost
    eng, user, ag, xk = fresh({"max_continuations": 1})
    send(eng, 0, ag, {"type": "user.command", "command": {"kind": "set_goal", "objective": "A"}})
    ask(eng, 0, ag, {"type": "user.message", "text": "Reach the goal"})
    assert run_until(eng, xk, "goal")
    send(eng, 0, ag, {"type": "user.command", "command": {"kind": "set_goal", "objective": "B"}})
    eng.run()
    assert not eng.ctx[xk][1].get("goal_evals"), eng.ctx[xk][1].get("goal_evals")
    send(eng, 0, ag, {"type": "user.command", "command": {"kind": "exit"}})
    eng.run()
    assert all_closed(eng) == [] and not eng.refusals
    # 4.2: TERM in the middle of a turn: every held EventRef is answered, and the agent ends
    eng, user, ag, xk = fresh()
    ask(eng, 0, ag, {"type": "user.message", "text": "Also update docs"})
    assert run_until(eng, xk, "model")
    assert eng.user_req(0, {"op": "send", "to": {"exec": ag}, "control": "term"})
    eng.run()
    root = [e for e in eng.dump()["execs"] if e["id"]["exec"] == ag][0]
    assert root["life"] == {"ended": "cancelled"}, root["life"]
    assert all_closed(eng) == [] and not eng.refusals
    # 4.3: the user withdraws its question while the agent works: the reply never resolves a withdrawn ref
    eng, user, ag, xk = fresh()
    ask(eng, 0, ag, {"type": "user.message", "text": "Also update docs"})
    assert run_until(eng, xk, "model")
    q = [r for r, st in eng.dump()["users"][0]["box"]["pout"] if "live" in st][-1]
    assert eng.user_req(0, {"op": "withdraw", "ref": q})
    eng.run()
    assert not eng.refusals and ("cancelled" in [o for _, o, _ in user.results])
    send(eng, 0, ag, {"type": "user.command", "command": {"kind": "exit"}})
    eng.run()
    assert all_closed(eng) == [] and not eng.refusals
    # 4.4: an interrupt from a sender without the right is rejected
    eng, user, ag, xk = fresh({"command_senders": {"interrupt": []}})
    ask(eng, 0, ag, {"type": "user.message", "text": "Also update docs"})
    assert run_until(eng, xk, "model")
    send(eng, 0, ag, {"type": "user.interrupt"})
    eng.run()
    assert "interrupt" in eng.ctx[xk][1].get("rejected_commands", [])
    assert any(o == "ok" and v and "Docs updated" in v for _, o, v in user.results)


# ------------------------------------------------------------------ scenario G: Core metadata operations (guards)
def scenario_core_operations():
    llm, ws = ScriptedLLM(llm_script), Workspace(FILES)
    shell = Shell("sandbox", {}, hold=["long job"])
    reg = registry(llm, ws, shell)
    reg["shell:exec"]["data"] = [["/work", "rw"]]
    reg["agent:general"]["data"] = [["/work", "rw"]]
    eng = Engine(reg)
    user = User()
    eng.join(0, user)
    ag = eng.create(0, "agent:general", None, caps=[], binds=eng.registry["agent:general"]["links"], scope=list(eng.registry))
    eng.run()
    assert not eng.core_register("llm:generate", {"kind": "native", "implHash": "other"})   # C1: no new meaning
    assert not eng.core_retire("llm:generate")                                              # in use: refused
    ask(eng, 0, ag, {"type": "user.message", "text": "Run the long job"})
    eng.run()                                                                               # the shell runs (held)
    sh = [e for e in eng.dump()["execs"] if e["kind"] == "native" and e["life"] == "active"
          and json.loads(e["intent"])["def"] == "shell:exec"][0]["id"]["exec"]
    assert not eng.core_assign(sh, "w1")                                                    # no such worker
    assert eng.core_register_worker("w1", ["shell:exec"]) and eng.core_assign(sh, "w1")
    ep1 = eng.assign[json.dumps(sh, sort_keys=True, separators=(",", ":"))][1]
    assert not eng.core_grant(sh, "w1", ep1, "/etc", "rw")                                 # outside its data access
    assert eng.core_grant(sh, "w1", ep1, "/work", "rw")
    assert eng.core_register_worker("w2", ["shell:exec"]) and eng.core_assign(sh, "w2")     # reassigned
    assert eng.grants == []                                                                 # the old grant is revoked
    assert not eng.core_grant(sh, "w1", ep1, "/work", "rw")                                # stale instance refused
    assert eng.core_publish("o1", "h") and eng.core_reference("o1", "ctx")
    assert not eng.core_gc("o1")                                                            # held: never collected
    assert eng.core_release("o1", "ctx") and eng.core_gc("o1")


# ------------------------------------------------------------------ scenario H: a refused proposal changes nothing
def scenario_rejection_atomicity():
    """A batch whose spawn breaks a Core guard (a definition its parent does not bind; a spawn kind that does not
    match the definition) is refused as a whole: no execution, no ref, no context change."""
    from sdk import Agent, X
    from kernel import canon
    rogue = Agent("rogue", "start")
    rogue.state("start", to=["sent"])(lambda x: (x._req("spawn", kind="native", intent=canon(
        {"def": "workspace:write", "args": {}, "caps": [], "config": {}})), x.goto("sent")))   # not bound by its parent
    rogue.state("sent", to=[])(lambda x: None)
    kindbad = Agent("kindbad", "start")
    kindbad.state("start", to=["sent"])(lambda x: (x._req("spawn", kind="native", intent=canon(
        {"def": "agent:general.sub", "args": {}, "caps": [], "config": {}})), x.goto("sent")))  # agent def as native
    kindbad.state("sent", to=[])(lambda x: None)
    nocaps = Agent("nocaps", "start")
    nocaps.state("start", to=["sent"])(lambda x: (x._req("spawn", kind="agent", intent=canon(
        {"def": "agent:general.sub", "args": {}, "config": {}})), x.goto("sent")))   # capabilities not stated
    nocaps.state("sent", to=[])(lambda x: None)
    badcfg = Agent("badcfg", "start")
    badcfg.state("start", to=["sent"])(lambda x: (x.invoke("subagent", {}, config={"colour": "red"}), x.goto("sent")))
    badcfg.state("sent", to=[])(lambda x: None)                              # a key outside the schema
    llm, ws, shell = ScriptedLLM(llm_script), Workspace(FILES), Shell("sandbox", {})
    reg = registry(llm, ws, shell)
    reg["workspace:write"] = {"kind": "native", "provider": ws.write}
    links = dict(reg["agent:general"]["links"])
    reg["rogue"] = {"kind": "agent", "program": rogue, "links": links, "slots": {i: 1 for i in links}}
    reg["kindbad"] = {"kind": "agent", "program": kindbad, "links": links, "slots": {i: 1 for i in links}}
    reg["nocaps"] = {"kind": "agent", "program": nocaps, "links": links, "slots": {i: 1 for i in links}}
    reg["badcfg"] = {"kind": "agent", "program": badcfg, "links": links, "slots": {i: 1 for i in links}}
    why = {"rogue": "not bound", "kindbad": "does not match", "nocaps": "states def, caps and config", "badcfg": "schema"}
    for name in ("rogue", "kindbad", "nocaps", "badcfg"):
        eng = Engine(reg)
        eng.join(0, User())
        x = eng.create(0, name, None, caps=[], binds=eng.registry[name]["links"], scope=list(eng.registry))
        xk = json.dumps(x, sort_keys=True, separators=(",", ":"))
        before = (json.dumps(eng.dump(), sort_keys=True), json.dumps(eng.ctx[xk], sort_keys=True))
        eng.run()
        after = (json.dumps(eng.dump(), sort_keys=True), json.dumps(eng.ctx[xk], sort_keys=True))
        assert eng.refusals and after == before, (name, eng.refusals)   # refused, and nothing changed
        assert any(why[name] in str(r) for r in eng.refusals), (name, eng.refusals)   # for the intended reason
    from engine import CoreRefusal
    base = {"kind": "agent", "program": rogue, "links": links, "slots": {i: 1 for i in links}}
    bad = {
        "unpublished": (dict(base), {}, "not published"),
        "user capabilities": (dict(base), {"caps": ["net"]}, "beyond user"),
        "import interface": ({**base, "imports": {"llm": 999}}, {}, "import llm"),
        "slot cardinality": ({**base, "slots": {**base["slots"], "llm": 0}}, {}, "cardinality"),
        "undeclared binding": ({**base, "slots": {}}, {}, "neither an import nor a slot"),
    }
    for case, (d, extra, reason) in bad.items():
        r = dict(reg)
        r["probe"] = d
        eng = Engine(r)
        eng.join(0, User())
        if case == "unpublished":
            eng.core_deprecate("probe")
        before = json.dumps(eng.dump(), sort_keys=True)
        try:
            eng.create(0, "probe", None, caps=extra.get("caps", []), binds=d["links"], scope=list(r))
            raise AssertionError(f"{case}: created")
        except CoreRefusal as e:
            assert reason in str(e), (case, str(e))
        assert json.dumps(eng.dump(), sort_keys=True) == before, case          # nothing committed


def record_vectors(path, limit=40):
    """Canonical SDK vectors (spec/sdk/agent-sdk.md): every state-function evaluation of the trace, view in and exact
    result out. Another SDK conforms when it reproduces every `expect`."""
    from sdk import Agent
    vecs, orig = [], Agent.evaluate

    def rec(self, view, env, state, data):
        r = orig(self, view, env, state, data)
        if len(vecs) < limit:
            vecs.append({"program": self.name, "config": env.get("config", {}), "view": view, "state": state,
                         "data": data, "expect": None if r is None else {"to": r[0], "data": r[1], "requests": r[2]}})
        return r
    Agent.evaluate = rec
    try:
        scenario_trace()
    finally:
        Agent.evaluate = orig
    with open(path, "w") as f:
        json.dump(vecs, f, indent=1, sort_keys=True)
    return len(vecs)


if __name__ == "__main__":
    first = scenario_trace()
    base = check_trace(*first)
    n = first[0].trace_steps
    print("trace: ok —", base, f"({n} scheduling steps)")
    points = sorted({3, n // 4, n // 2, 3 * n // 4, n - 2})
    for k in points:
        run = scenario_trace(crash_at=k)
        assert ("crash",) in run[0].log, k                           # the crash really happened
        r = check_trace(*run)
        assert r == base, (k, r, base)
    print(f"trace with a crash at steps {points}: ok, same result")
    scenario_interrupt()
    print("interrupt: ok")
    scenario_withdraw()
    print("interrupt while an approval is pending (withdraw): ok")
    scenario_goal_and_compaction()
    print("goal continuation and compaction: ok")
    scenario_counterexamples()
    print("review counterexamples (partial batch interrupt, steer EventRef, dynamic tool): ok")
    scenario_lifecycle_counterexamples()
    print("goal change during evaluation, TERM mid-turn, withdrawn question, interrupt rights: ok")
    scenario_core_operations()
    print("Core operations (registry, assignment, grants, retention guards): ok")
    scenario_rejection_atomicity()
    print("rejection atomicity (unbound definition, kind mismatch, unstated capabilities, configuration outside the schema; create: unpublished, beyond user capabilities, import interface, slot cardinality, undeclared binding): ok")
    out = os.path.join(HERE, "..", "..", "spec", "sdk", "vectors", "agent-general-trace.json")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    print("SDK vectors recorded:", record_vectors(out))
