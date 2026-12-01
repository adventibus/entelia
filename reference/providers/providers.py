"""Scripted providers: native workers that act through the kernel's native operations. Their memory is the outside
world, so it survives an engine crash (a re-dispatched execution gets the same answer: deduplication by execution)."""
import zlib
import json


def _key(view):
    return json.dumps(view["id"], sort_keys=True)


class ScriptedLLM:
    """`llm:generate`: answers from a script, one response per execution, in call order."""
    def __init__(self, script):
        self.script, self.by_exec, self.calls = script, {}, []

    def __call__(self, args, view, env):
        k = _key(view)
        if k not in self.by_exec:
            self.calls.append(args)
            resp = self.script(args, len(self.calls) - 1)
            self.by_exec[k] = resp
        resp = self.by_exec[k]
        if resp == "PENDING":
            return None
        return [("end", "ok" if not resp.get("error") else "failed", resp)]


class Workspace:
    """`workspace:read`, `workspace:list`, `workspace:write` over in-memory files."""
    def __init__(self, files):
        self.files = dict(files)

    def read(self, args, view, env):
        p = args["path"]
        if p in self.files:
            return [("end", "ok", {"path": p, "content": self.files[p], "version": zlib.crc32(self.files[p].encode()) & 0xffff})]
        return [("end", "failed", {"error": "not_found", "path": p})]

    def list(self, args, view, env):
        pre = args.get("prefix", "")
        items = []
        for p, c in sorted(self.files.items()):
            if p.startswith(pre) and p.endswith("SKILL.md"):
                first = c.splitlines()[0] if c else ""
                items.append({"path": p, "name": p.split("/")[-2], "description": first.lstrip("# ")})
        return [("end", "ok", {"skills": items})]

    def write(self, args, view, env):
        self.files[args["path"]] = args["content"]
        return [("end", "ok", {"path": args["path"]})]


class Shell:
    """`shell:exec`: a local direct shell or the OpenSandbox shell (mocked); one sandbox per owner (M23)."""
    def __init__(self, mode, outputs, hold=()):
        self.mode, self.outputs, self.hold, self.sandboxes, self.ran = mode, outputs, set(hold), {}, []

    def __call__(self, args, view, env):
        cmd = args["command"]
        if cmd in self.hold:
            return None                        # still running (an interruptible long command)
        owner = args.get("owner", "agent")
        if self.mode == "sandbox":
            self.sandboxes.setdefault(owner, {"created": True})
        self.ran.append(cmd)
        out = self.outputs.get(cmd, {"stdout": "", "exit_code": 0})
        return [("end", "ok", {**out, "mode": self.mode})]
