"""agent:general — the general agentic harness as one Entelia agent program (docs/plans/0.0.2-agent-general.md).

Written only with the canonical SDK (reference/runtime/driver/sdk.py): every state function is one transaction; every
outside interaction is an effect request; all resumable state is in (S, D). No loop, task, callback or I/O inside.
"""
from sdk import Agent, child_of, ix_key

agent = Agent("agent:general", "bootstrap")


def _init(env, args):
    args = args or {}
    d = {"conversation": [], "context": {"instructions": None, "skills": [], "loaded": {}},
         "pending_inputs": [], "pending_commands": [], "pending_steering": [], "turn": None, "load": None,
         "tool_batch": None, "goal": None, "drain": None, "sends": [], "questions": [], "usage": {"turns": 0},
         "turn_seq": 0, "exit": False}
    if args.get("task"):                                            # §2.1: the creation input is the first turn
        d["pending_inputs"].append({"text": args["task"], "ref": None, "sender": None})
    if args.get("goal"):
        d["goal"] = {"objective": args["goal"], "active": True, "continuations": 0}
    return d


agent.init = _init


def held(x, ref):
    return ref is not None and ref in x.held()


def cfg(x, k, default=None):
    return x.config.get(k, default)


# ------------------------------------------------------------------ prelude (common branches, §9): never moves S
def prelude(x):
    d = x.data
    for q in d["questions"]:                                        # §12.6: a child's question is never queued
        if not q.get("forwarded"):                                  # behind the turn: forward it to the user
            x.forward(q["ref"], x.parent)
            q["forwarded"] = True
            return
    for ev in list(d.get("goal_evals", [])):                        # evaluations of a replaced goal (4.1)
        if not (d["goal"] and ev["objective"] == d["goal"]["objective"]) and x.observe(ev["ref"]).ready:
            x.consume(ev["ref"])
            d["goal_evals"].remove(ev)
            return
    for r in list(d.get("acks", [])):                               # EventRef accountability (§8)
        d["acks"].remove(r)
        if r in x.held():
            x.resolve(r, "ok", {"accepted": True})
            return
    for s in list(d["sends"]):                                      # sends that failed leave Ready(Failed)
        if x.observe(s).ready:
            x.consume(s)
            d["sends"].remove(s)
            return


agent.set_prelude(prelude)


# ------------------------------------------------------------------ bootstrap and context (§6, §7)
@agent.state("bootstrap", to=["context"])
def bootstrap(x):
    x.data["load"] = {"purpose": "bootstrap",
                      "instructions": x.invoke("workspace_read", {"path": "AGENTS.md"}),
                      "skills": x.invoke("workspace_list", {"prefix": ".agents/skills"}),
                      "memory": x.invoke("workspace_read", {"path": ".agents/MEMORY.md"}),
                      "reads": []}
    x.goto("context")


@agent.state("context", to=["context", "idle", "prepare"])
def context(x):
    d, load = x.data, x.data["load"]
    changed = False
    for k in ("instructions", "skills", "memory"):
        ref = load.get(k)
        if ref and x.observe(ref).ready:
            r = x.consume(ref)
            load[k] = None
            changed = True
            if k == "memory":
                d["context"]["memory"] = r.value["content"] if r.ok else None
            elif k == "instructions":
                d["context"]["instructions"] = r.value["content"] if r.ok else None    # unavailable: recorded
            else:
                d["context"]["skills"] = r.value["skills"] if r.ok else []
    for rd in list(load["reads"]):
        if x.observe(rd["ref"]).ready:
            r = x.consume(rd["ref"])
            load["reads"].remove(rd)
            if r.ok:
                d["context"]["loaded"][rd["name"]] = r.value["content"]
            changed = True
    if load["instructions"] is None and load["skills"] is None and load.get("memory") is None and not load["reads"]:
        purpose = load["purpose"]
        d["load"] = None
        x.goto("prepare" if purpose == "turn" else "idle")
        return
    if not changed:
        return                                                      # rest: nothing ready


# ------------------------------------------------------------------ idle: commands, input, goal (§9)
@agent.state("idle", to=["prepare", "context", "drain", "close"])
def idle(x):
    d = x.data
    if d["exit"]:
        x.goto("close")
        return
    if d["pending_commands"]:
        c = d["pending_commands"].pop(0)
        kind = c["kind"]
        if kind == "load_skill":
            sk = next((s for s in d["context"]["skills"] if s["name"] == c["name"]), None)
            if sk:
                d["load"] = {"purpose": "command", "instructions": None, "skills": None,
                             "reads": [{"name": sk["name"], "ref": x.invoke("workspace_read", {"path": sk["path"]})}]}
                x.goto("context")
        elif kind == "reload_context":
            d["load"] = {"purpose": "command", "instructions": x.invoke("workspace_read", {"path": "AGENTS.md"}),
                         "skills": x.invoke("workspace_list", {"prefix": ".agents/skills"}), "reads": []}
            x.goto("context")
        elif kind == "clear":
            for inp in d["pending_inputs"]:                         # §8.1: held EventRefs are resolved, never dropped
                if held(x, inp["ref"]):
                    x.resolve(inp["ref"], "cancelled")
            d["pending_inputs"], d["conversation"] = [], []
        elif kind == "compact":
            d["compact_requested"] = True
        return
    if d["pending_inputs"]:
        inp = d["pending_inputs"].pop(0)
        d["turn_seq"] += 1
        d["turn"] = {"id": d["turn_seq"], "input": inp, "model_ref": None, "compact_ref": None, "result": None,
                     "iteration": 0}
        d["conversation"].append({"role": "user", "content": inp["text"]})
        d["usage"]["turns"] += 1
        x.goto("prepare")
        return
    g = d["goal"]
    if g and g["active"] and g.get("continue"):
        g["continue"] = False
        d["turn_seq"] += 1
        d["turn"] = {"id": d["turn_seq"], "input": {"text": "continue the goal", "ref": None, "sender": None},
                     "model_ref": None, "compact_ref": None, "result": None, "iteration": 0}
        d["conversation"].append({"role": "user", "content": "continue the goal"})
        x.goto("prepare")


# ------------------------------------------------------------------ prepare: prompt assembly (§10)
def assemble(x):
    d = x.data
    return {"instructions": cfg(x, "instructions", "You are a helpful assistant."),
            "project": d["context"]["instructions"],
            "memory": d["context"].get("memory"),
            "skills": [s["name"] for s in d["context"]["skills"]],
            "loaded": sorted(d["context"]["loaded"]),
            "active_skills": [{"name": k, "content": v} for k, v in sorted(d["context"]["loaded"].items())],
            "tools": [{"name": n, "definition": x.bindings.get(ALIASES.get(n, n), "internal")} for n in tool_names(x)],
            "goal": d["goal"]["objective"] if d["goal"] and d["goal"]["active"] else None,
            "turn": d["turn"]["id"],
            "messages": d["conversation"]}


@agent.state("prepare", to=["compact", "model"])
def prepare(x):
    d, t = x.data, x.data["turn"]
    for s in d["pending_steering"]:                                 # safe boundary: no tool call is open here
        d["conversation"].append({"role": "user", "content": "[steer] " + s["text"]})
    d["pending_steering"] = []
    if (d.get("compact_requested") or len(d["conversation"]) > cfg(x, "compact_at", 1000)) and not t.get("compacted"):
        # §13: the prefix to compact and the boundary to keep (the current turn) are fixed at request time
        t["keep_from"] = max(i for i, m in enumerate(d["conversation"])
                             if m["role"] == "user" and not str(m["content"]).startswith("[steer]"))
        t["compact_ref"] = x.invoke("llm", {"compact": d["conversation"][:t["keep_from"]]})
        t["compacted"] = True
        d["compact_requested"] = False
        x.goto("compact")
        return
    t["iteration"] += 1
    t["model_ref"] = x.invoke("llm", assemble(x))
    x.goto("model")


@agent.state("compact", to=["prepare"])
def compact(x):
    t = x.data["turn"]
    r = x.observe(t["compact_ref"])
    if not r.ready:
        return
    x.consume(t["compact_ref"])
    t["compact_ref"] = None
    if r.ok:
        keep = x.data["conversation"][t["keep_from"]:]
        x.data["conversation"] = [{"role": "system", "content": "[summary] " + r.value["summary"]}] + keep
    x.goto("prepare")


# ------------------------------------------------------------------ model (§11)
@agent.state("model", to=["tools", "reply", "prepare"])
def model(x):
    d, t = x.data, x.data["turn"]
    r = x.observe(t["model_ref"])
    if not r.ready:
        return
    x.consume(t["model_ref"])
    t["model_ref"] = None
    if not r.ok:
        if t["iteration"] < cfg(x, "max_model_retries", 2):
            x.goto("prepare")
        else:
            t["result"] = {"error": "model failed"}
            x.goto("reply")
        return
    resp = r.value
    d["conversation"].append({"role": "assistant", "content": resp.get("content"), "tool_calls": resp.get("tool_calls")})
    if resp.get("tool_calls"):
        d["tool_batch"] = {"turn": t["id"], "calls": [
            {"id": c["id"], "name": c["name"], "arguments": c["arguments"], "phase": "planned", "ref": None,
             "result": None} for c in resp["tool_calls"]]}
        x.goto("tools")
    else:
        t["result"] = resp.get("content")
        x.goto("reply")


# ------------------------------------------------------------------ tools (§12)
INTERNAL = {"llm", "workspace_read", "workspace_list"}          # bindings the harness uses itself, not tools
ALIASES = {"delegate": "subagent"}


def tool_names(x):
    """The tools shown to the model: the internal `load_skill`, and every linked binding that is a tool (dynamic)."""
    names = ["load_skill"] + sorted(b for b in x.bindings if b not in INTERNAL)
    return [n for n, b in ALIASES.items() if b in x.bindings and n not in names] + names


def needs_approval(x, call):
    """Approval by the bound definition's identity (4.5), not by the tool's name."""
    key = x.bindings.get(ALIASES.get(call["name"], call["name"]))
    return key in cfg(x, "require_approval", ["shell:exec"])


def start_tool(x, call):
    """Request the effect of one approved or approval-free call."""
    d = x.data
    if call["name"] == "load_skill":
        sk = next((s for s in d["context"]["skills"] if s["name"] == call["arguments"]["name"]), None)
        if sk is None:
            call["phase"], call["result"] = "collected", {"error": "unknown skill"}
            return
        call["ref"] = x.invoke("workspace_read", {"path": sk["path"]})
    elif call["name"] == "shell" and "shell" in x.bindings:
        call["ref"] = x.invoke("shell", {**call["arguments"], "owner": "agent"})
    elif ALIASES.get(call["name"], call["name"]) in x.bindings and call["name"] not in INTERNAL:
        b = ALIASES.get(call["name"], call["name"])                 # any linked effect or agent (dynamic tools)
        if not isinstance(call["arguments"], dict):
            call["phase"], call["result"] = "collected", {"error": "arguments must be an object"}
            return
        call["ref"] = x.invoke(b, call["arguments"])
    else:
        call["phase"], call["result"] = "collected", {"error": f"unknown tool {call['name']}"}   # back to the model
        return
    call["phase"] = "execution"


@agent.state("tools", to=["prepare"])
def tools(x):
    d = x.data
    calls = d["tool_batch"]["calls"]
    progressed = False
    for c in calls:                                                # 1. consume ready results
        if c["phase"] == "execution" and x.observe(c["ref"]).ready:
            r = x.consume(c["ref"])
            c["phase"], c["result"] = "collected", r.value if r.ok else {"error": r.outcome, "value": r.value}
            if c["name"] == "load_skill" and r.ok:
                d["context"]["loaded"][c["arguments"]["name"]] = r.value["content"]
            progressed = True
    for c in calls:                                                # 2. ready approvals: consume + request, atomically
        if c["phase"] == "approval" and x.observe(c["ref"]).ready:
            r = x.consume(c["ref"])
            approved = r.ok and isinstance(r.value, dict) and r.value.get("approved") and \
                r.value.get("digest") == digest(c)
            if approved:
                start_tool(x, c)
            else:
                c["phase"], c["result"] = "collected", {"error": "rejected by approval"}
            progressed = True
    running = sum(1 for c in calls if c["phase"] in ("approval", "execution"))
    for c in calls:                                                # 3/4. approvals or effects for planned calls
        if c["phase"] == "planned" and running < cfg(x, "max_parallel_tools", 8):
            running += 1
            if needs_approval(x, c):
                c["ref"] = x.ask(x.parent, {"type": "approval.request", "tool": c["name"],
                                            "arguments": c["arguments"], "digest": digest(c)})
                d.setdefault("ask_kinds", {})[ix_key(c["ref"])] = "ask"
                c["phase"] = "approval"
            else:
                start_tool(x, c)
            progressed = True
    if all(c["phase"] == "collected" for c in calls):              # 5. complete: results in the original call order
        for c in calls:
            d["conversation"].append({"role": "tool", "id": c["id"], "content": c["result"]})
        d["tool_batch"] = None
        x.goto("prepare")
        return
    if not progressed:
        return                                                     # 6. rest


def digest(call):
    import hashlib, json
    return hashlib.sha256(json.dumps([call["name"], call["arguments"]], sort_keys=True).encode()).hexdigest()[:16]


# ------------------------------------------------------------------ reply, goal (§14, §15)
@agent.state("reply", to=["idle", "goal", "close"])
def reply(x):
    d, t = x.data, x.data["turn"]
    inp = t["input"]
    if held(x, inp.get("ref")):
        x.resolve(inp["ref"], "ok", {"reply": t["result"]})
    elif inp.get("sender"):
        d["sends"].append(x.send(inp["sender"], {"type": "agent.reply", "text": t["result"]}))
    d["last_result"] = t["result"]
    d["turn"] = None
    if cfg(x, "mode") == "one_shot":
        x.goto("close")
    elif d["goal"] and d["goal"]["active"]:
        d.setdefault("goal_evals", []).append(
            {"ref": x.invoke("llm", {"goal_eval": d["goal"]["objective"], "last": t["result"]}),
             "objective": d["goal"]["objective"]})
        x.goto("goal")
    else:
        x.goto("idle")


@agent.state("goal", to=["idle"])
def goal(x):
    g, evals = x.data["goal"], x.data.get("goal_evals", [])
    mine = [e for e in evals if g and e["objective"] == g["objective"]]
    if not mine:                                                   # the goal changed meanwhile: nothing to judge
        x.goto("idle")
        return
    ev = mine[-1]
    r = x.observe(ev["ref"])
    if not r.ready:
        return
    x.consume(ev["ref"])
    evals.remove(ev)
    g["continuations"] += 1
    if r.ok and not r.value.get("satisfied") and g["continuations"] < cfg(x, "max_continuations", 3):
        g["continue"] = True
    else:
        g["active"] = False
    x.goto("idle")


# ------------------------------------------------------------------ drain: interrupt (§16), close (ending)
def owned_exec(x, ref):
    """The execution a creation ref created, if it is one of ours."""
    if ref["owner"] == {"exec": x.id}:
        return child_of({"exec": x.id}, ref["n"])
    return None


def settle(x, refs, kinds):
    """One clean-up step over our refs: consume ready ones; otherwise end one live interaction. Returns True if it
    recorded something."""
    ready = [r for r in refs if x.observe(r).ready]
    if ready:
        for r in ready:
            x.consume(r)
        return True
    for r in refs:
        if x.observe(r).live:
            if kinds.get(ix_key(r)) == "ask":
                x.withdraw(r)                                      # M21: withdraw our question
            else:
                x.kill(owned_exec(x, r))                           # a child: kill, in its own call (M21)
            return True
    return False


@agent.state("drain", to=["idle", "close"])
def drain(x):
    d, plan = x.data, x.data["drain"]
    live = [r for r in plan["refs"] if x.observe(r).status != "absent"]
    plan["refs"] = live
    if live:
        settle(x, live, {**x.data.get("ask_kinds", {}), **plan["kinds"]})
        return
    t = d["turn"]                                                  # settled: close the interrupted turn
    if t and held(x, t["input"].get("ref")):
        x.resolve(t["input"]["ref"], "cancelled")
    if d["tool_batch"]:
        for c in d["tool_batch"]["calls"]:                          # history stays well-formed: every call answered
            content = c["result"] if c["phase"] == "collected" else {"error": "interrupted"}
            d["conversation"].append({"role": "tool", "id": c["id"], "content": content})
    d["turn"], d["tool_batch"], d["drain"] = None, None, None
    x.goto("close" if d["exit"] else "idle")


@agent.state("close", to=[])
def close(x):
    d = x.data
    for r in x.held():                                             # every held EventRef is answered (from P, not D)
        x.resolve(r, "cancelled")
        return
    refs = [r for r, _ in x._view["pout"]]
    kinds = d.get("ask_kinds", {})
    if refs and settle(x, refs, kinds):
        return
    if x.life == "active":
        x.end("ok", d.get("last_result"))


agent.set_ending(close)


# ------------------------------------------------------------------ handlers (§8): no requests, ever
def plan_of(d):
    refs, kinds = [], {}
    t = d["turn"]
    if t:
        for k in ("model_ref", "compact_ref"):
            if t.get(k):
                refs.append(t[k])
    if d["tool_batch"]:
        for c in d["tool_batch"]["calls"]:
            if c["ref"] and c["phase"] in ("approval", "execution"):
                refs.append(c["ref"])
                if c["phase"] == "approval":
                    kinds[ix_key(c["ref"])] = "ask"
    return {"refs": refs, "kinds": kinds}


ACTIVE = ["idle", "prepare", "compact", "model", "tools", "reply", "goal", "context"]


@agent.handler("user.message", to="drain")
def on_message(x, ev, body):
    if body.get("mode") == "interrupt":
        return on_interrupt(x, ev, body)
    x.data["pending_inputs"].append({"text": body["text"], "ref": ev["ref"], "sender": ev["sender"]})


@agent.handler("agent.message")
def on_agent_message(x, ev, body):
    x.data["pending_inputs"].append({"text": body["text"], "ref": ev["ref"], "sender": ev["sender"]})


@agent.handler("user.steer")
def on_steer(x, ev, body):
    x.data["pending_steering"].append({"text": body["text"]})
    ack(x, ev)


def ack(x, ev):
    """A message that carries an EventRef but needs no answer of its own is acknowledged by the prelude."""
    if ev["ref"] is not None:
        x.data.setdefault("acks", []).append(ev["ref"])


@agent.handler("agent.question")
def on_question(x, ev, body):
    x.data["questions"].append({"ref": ev["ref"], "text": body.get("text")})


def allowed(x, ev, kind):
    senders = x.config.get("command_senders", {}).get(kind, ["user", "parent"])
    s = ev["sender"]
    return ("user" in senders and "user" in s) or ("parent" in senders and s == x.parent)


@agent.handler("user.command", to="drain")
def on_command(x, ev, body):
    c = body["command"]
    ack(x, ev)
    if not allowed(x, ev, c["kind"]):
        x.data.setdefault("rejected_commands", []).append(c["kind"])
        return
    if c["kind"] == "interrupt":
        return on_interrupt(x, ev, body)
    if c["kind"] == "exit":
        x.data["exit"] = True
        if x.state not in ("idle", "drain", "close"):
            on_interrupt(x, ev, body)
        return
    if c["kind"] in ("set_goal", "pause_goal", "clear_goal"):
        if c["kind"] == "set_goal":
            x.data["goal"] = {"objective": c["objective"], "active": True, "continuations": 0}
        elif x.data["goal"]:
            x.data["goal"]["active"] = False
        return
    x.data["pending_commands"].append(c)


@agent.handler("user.interrupt", to="drain")
def on_interrupt(x, ev, body):
    d = x.data
    if body.get("type") == "user.interrupt":
        ack(x, ev)
    if not allowed(x, ev, "interrupt"):                            # 4.4: same sender check as commands
        d.setdefault("rejected_commands", []).append("interrupt")
        return
    if x.state in ("bootstrap", "context", "close"):
        return
    p = plan_of(d)
    if d["drain"]:                                                 # a repeated interrupt merges, never overwrites
        d["drain"]["refs"] += [r for r in p["refs"] if r not in d["drain"]["refs"]]
        d["drain"]["kinds"].update(p["kinds"])
    else:
        d["drain"] = p
    x.goto("drain")


# ------------------------------------------------------------------ configuration schema
# The keys a definition of agent:general accepts (Core `ConfigOK`): every override and default must be one of them.
CONFIG_SCHEMA = ["mode", "instructions", "compact_at", "max_continuations", "max_model_retries", "max_parallel_tools",
                 "require_approval", "command_senders"]

# ------------------------------------------------------------------ data schema and state requirements (§3)
KEYS = {"conversation": list, "context": dict, "pending_inputs": list, "pending_commands": list,
        "pending_steering": list, "goal": (dict, type(None)), "drain": (dict, type(None)), "sends": list,
        "questions": list, "usage": dict, "turn_seq": int, "exit": bool}
REQUIRES = {"context": ["load"], "prepare": ["turn"], "compact": ["turn"], "model": ["turn"], "tools": ["tool_batch"],
            "reply": ["turn"], "goal": ["goal"], "drain": ["drain"]}


def data_schema(state, d):
    errs = [k for k, t in KEYS.items() if not isinstance(d.get(k), t)]
    errs += [f"{state} requires {k}" for k in REQUIRES.get(state, []) if d.get(k) is None]
    return errs


agent.data_schema = data_schema
