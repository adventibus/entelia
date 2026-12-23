#!/usr/bin/env python3
"""Plants one defect at a time in a copy of the Engine and requires the replay of Formal's
reference runs to fail (C-05; docs/spec/verification.md §3a). The credential scope (engine.md
§18) is access control outside Formal: its mutants require the oracle to fail the recorded
history of `test_client.py::test_the_oracle_checks_a_credentials_scope` instead.

    scripts/engine_mutations.py [--out DIR] [--only NAME]

A copy of the committed tree is built unchanged (every run must pass) and then once per mutant.
Each replacement must apply exactly once, so a mutant that no longer fits the code is an error and
not a silent pass. A mutant counts as caught only if a run fails its comparison (`Mismatch`); a
build failure or a server that does not start is an error. Exits non-zero unless all are caught."""

from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
DISPATCH = "crates/entelia-engine/src/kernel/dispatch.rs"
COMMIT = "crates/entelia-engine/src/kernel/commit.rs"
HISTORY = "crates/entelia-engine/src/kernel/history.rs"
REALIZE = "crates/entelia-engine/src/execution/realization.rs"
CREDENTIALS = "crates/entelia-engine/src/workers/credentials.rs"
HTTP = "crates/entelia-server/src/http.rs"

# name → (file, text, replacement)
MUTANTS = {
    "acquire: a held right is ignored": (
        DISPATCH, "if tx.right(&cre)?.is_some() {\n                return Err(EngineError::RightHeld);",
        "if tx.right(&cre)?.is_some_and(|r| r.n > 0) {\n                return Err(EngineError::RightHeld);"),
    "acquire: the observation point is one late": (
        DISPATCH, "let observed_at = meta.journal_length;", "let observed_at = meta.journal_length + 1;"),
    "commit: an earlier count is accepted": (
        COMMIT, "if right.n != r.n {\n            return Err(EngineError::StaleRight);",
        "if right.n < r.n {\n            return Err(EngineError::StaleRight);"),
    "commit: the view keeps the program's local names": (
        REALIZE, "(Endpoint::new(rho.get(&p.chan).copied().unwrap_or(p.chan), p.sign), incoming.clone())",
        "(Endpoint::new(p.chan, p.sign), incoming.clone())"),
    "read: messages that arrived since the view are dropped": (
        REALIZE, "let step = RealizedStep::Read { q, u: residual, v: v.clone() };\n                change::apply(resources, &a, &step, at.generation, at.record, i).map_err(|e| w.lift(e))?;",
        "let step = RealizedStep::Read { q, u: residual, v: v.clone() };\n                change::apply(resources, &a, &step, at.generation, at.record, i).map_err(|e| w.lift(e))?;\n"
        "                let mut dropped = w.channel(resources, q.chan)?;\n                dropped.end_mut(q.sign).h = Payload::default();\n"
        "                resources.put_channel(&dropped).map_err(RealizationError::Resources)?;"),
    "write: nothing reaches the channel": (
        REALIZE, "end.h = end.h.checked_add(v).map_err(|_| Error::CountLimit)?;",
        "let _ = end.h.checked_add(v).map_err(|_| Error::CountLimit)?;"),
    "spawn: the child is named by the first generation": (
        REALIZE, "let child = Identity::At { generation: at.generation, record: at.record, step: i };",
        "let child = Identity::At { generation: 0, record: at.record, step: i };"),
    "dup: the far end stays with the actor": (
        REALIZE, "resources.put_channel(&new_channel(*f, identity, *sigma, *a, *target))?;",
        "resources.put_channel(&new_channel(*f, identity, *sigma, *a, *a))?;"),
    "xfer: the endpoint is not transferred": (
        REALIZE, "channel.end_mut(p.sign).owner = *target;", "channel.end_mut(p.sign).owner = *actor;"),
    "close: the channel stays": (
        REALIZE, "resources.delete_channel(e)?;", "resources.put_channel(&channel)?;"),
    "term: the executor stays": (
        REALIZE, "resources.delete_executor(a)?;", "let _ = a;"),
    "restore: a generation is skipped": (  # kept as it was, the API's own check refuses the answer first
        HISTORY, "meta.generation += 1;\n            meta.journal_length = prefix;",
        "meta.generation += 2;\n            meta.journal_length = prefix;"),
    "restore: rights survive": (HISTORY, "            tx.delete_all_rights()?;\n", ""),
    "restore: the state of the last record": (
        HISTORY, "let (state, decls) = rebuild(tx, &meta, prefix)?;",
        "let (state, decls) = rebuild(tx, &meta, meta.journal_length)?;"),
    "restore: a forgotten point is restorable as the horizon": (
        HISTORY, "    ) -> Result<RestoreResult, EngineError> {\n        let result = self.write(|tx| {\n            let now = self.clock.now_ms();\n            let mut meta = meta(tx)?;",
        "    ) -> Result<RestoreResult, EngineError> {\n        let result = self.write(|tx| {\n            let now = self.clock.now_ms();\n            let mut meta = meta(tx)?;\n            let prefix = prefix.max(meta.horizon);"),
    "restore: beyond the journal means its end": (
        HISTORY, "if prefix > meta.journal_length {\n                return Err(EngineError::BadPrefix);\n            }\n            if prefix < meta.horizon {\n                // D13",
        "let prefix = prefix.min(meta.journal_length);\n            if prefix < meta.horizon {\n                // D13"),
    "forget: nothing is forgotten at the journal's end": (
        HISTORY, "if before <= meta.horizon {\n                    return Ok(Err(result(&meta)));",
        "if before <= meta.horizon || before == meta.journal_length {\n                    return Ok(Err(result(&meta)));"),
}


# The scope is defended twice: the server's quick check and the Engine's own in the acquire's
# transaction. Each mutant removes both for one kind of acquire, so that an out-of-scope executor is
# given and only the oracle can tell. name → [(file, text, replacement), …]
SCOPE_MUTANTS = {
    "scope: a named acquire of another class is given": [
        (HTTP, "if !class.is_some_and(|c| allowed.contains(&c)) {", "if false && !class.is_some_and(|c| allowed.contains(&c)) {"),
        (CREDENTIALS, "Some(classes) if !class.is_some_and(", "Some(classes) if false && !class.is_some_and("),
    ],
    "scope: an offer is not narrowed to the credential's classes": [
        (HTTP, "(None, Some(a)) => Some(a.clone()),", "(None, Some(_)) => None,"),
        (CREDENTIALS, "(Some(scope), None) => Some(scope),", "(Some(_), None) => None,"),
        (CREDENTIALS, "Some(classes) if !class.is_some_and(", "Some(classes) if false && !class.is_some_and("),
    ],
}
SCOPE_TEST = "tests/test_client.py::test_the_oracle_checks_a_credentials_scope"


def fail(why: str) -> None:
    sys.exit(f"engine mutations: FAILED: {why}")


def main() -> None:
    args = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    args.add_argument("--out", type=Path, default=REPO / "target" / "mutations")
    args.add_argument("--only")
    a = args.parse_args()
    out = a.out.resolve()
    tree = out / "tree"
    shutil.rmtree(tree, ignore_errors=True)
    tree.mkdir(parents=True)
    archive = out / "tree.tar"
    subprocess.run(["git", "archive", "--format=tar", "-o", archive, "HEAD"], cwd=REPO, check=True)
    # -m: files dated now, so a build left in --out by an earlier run's mutant is never taken as current
    subprocess.run(["tar", "xmf", archive, "-C", tree], check=True)
    archive.unlink()
    env = {**os.environ, "CARGO_TARGET_DIR": str(out / "target")}
    subprocess.run(["cargo", "build", "-q", "--locked", "--release", "-p", "entelia-test-oracle", "--bin", "oracle-check"],
                   cwd=tree, env=env, check=True)

    def replay(name: str, tests: list[str] | None = None) -> tuple[int, str]:
        built = subprocess.run(["cargo", "build", "-q", "--locked", "-p", "entelia-server"], cwd=tree, env=env,
                               capture_output=True, text=True)
        if built.returncode:
            fail(f"{name}: does not build\n{built.stderr[-3000:]}")
        sdk = tree / "sdk" / "python"
        done = subprocess.run(
            [sys.executable, "-m", "pytest", "-q", "--tb=line", "-p", "no:cacheprovider", f"--basetemp={out / 'tmp'}",
             *(tests or [str(sdk / "tests" / "test_formal_vectors.py"), "-k", "test_the_engine_does_what_formal_computes"])],
            cwd=sdk, capture_output=True, text=True,
            env={**env, "PYTHONPATH": str(sdk / "src"), "ENTELIA_SERVER_BIN": str(out / "target/debug/entelia-server"),
                 "ENTELIA_ORACLE_BIN": str(out / "target/release/oracle-check")})
        return done.returncode, done.stdout

    code, text = replay("unchanged")
    if code:
        fail(f"the unchanged Engine does not pass\n{text[-3000:]}")
    code, text = replay("unchanged", [SCOPE_TEST])
    if code:
        fail(f"the unchanged Engine does not pass the scope test\n{text[-3000:]}")
    print("unchanged: passes", flush=True)
    missed = []
    for name, edits in SCOPE_MUTANTS.items():
        if a.only and a.only != name:
            continue
        sources = {}
        for file, old, new in edits:
            path = tree / file
            sources.setdefault(path, path.read_text())
            source = path.read_text()
            if source.count(old) != 1:
                fail(f"{name}: its text occurs {source.count(old)} times in {file}")
            path.write_text(source.replace(old, new))
        try:
            code, text = replay(name, [SCOPE_TEST])
        finally:
            for path, source in sources.items():
                path.write_text(source)
        caught = code != 0 and "acquired under the credential" in text
        print(f"{'caught' if caught else 'MISSED'}: {name}: {'the oracle fails the history' if caught else 'no oracle failure'}", flush=True)
        if not caught:
            missed.append(name)
            (out / f"missed-{len(missed)}.log").write_text(text)
    for name, (file, old, new) in MUTANTS.items():
        if a.only and a.only != name:
            continue
        path = tree / file
        source = path.read_text()
        if source.count(old) != 1:
            fail(f"{name}: its text occurs {source.count(old)} times in {file}")
        path.write_text(source.replace(old, new))
        try:
            code, text = replay(name)
        finally:
            path.write_text(source)
        runs = sum(line.startswith("E ") and "Mismatch" in line for line in text.splitlines())
        print(f"{'caught' if runs else 'MISSED'}: {name}: {runs} runs differ", flush=True)
        if not runs:
            missed.append(name)
            (out / f"missed-{len(missed)}.log").write_text(text)
    if missed:
        fail(f"not caught: {missed}")
    print("engine mutations: all caught")


if __name__ == "__main__":
    main()
