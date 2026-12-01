import KernelCodec

/-!
# entelia-kernel: JSON lines over stdio

Each input line is one command; each output line is `{"ok": true, ...}` or `{"ok": false, "refused": ...}`. The
state lives in this process; the driver journals accepted commands and replays them after a simulated crash.
Encodings follow `spec/types/types.md`; values (bodies) are canonical JSON text carried as strings.
-/

open Lean Entelia.Model Entelia.Kernel

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) (σ : S) (users : List Nat) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let out : S × List Nat × Json :=
    match Json.parse line with
    | .error e => (σ, users, Json.mkObj [("ok", false), ("error", e)])
    | .ok j => match step σ users j with
      | .ok r => r
      | .error e => (σ, users, Json.mkObj [("ok", false), ("error", e)])
  stdout.putStrLn out.2.2.compress
  stdout.flush
  loop stdin stdout out.1 out.2.1

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout) Sys.init []
