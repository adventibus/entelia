import CoreLib

/-! # entelia-core: the Core oracle, JSON lines over stdio (see `CoreLib.lean`). -/

open Lean Entelia.CoreOracle

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) (kc : KC) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let out : KC × Json :=
    match Json.parse line with
    | .error e => (kc, Json.mkObj [("ok", false), ("error", e)])
    | .ok j => match coreStep kc j with
      | .ok r => r
      | .error e => (kc, Json.mkObj [("ok", false), ("error", e)])
  stdout.putStrLn out.2.compress
  stdout.flush
  loop stdin stdout out.1

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout) KC.init
