//! JSON lines over stdio, the same protocol as the Lean oracle (`reference/runtime/kernel/Main.lean`).
use entelia_kernel::json::{step_line, State};
use std::io::{BufRead, Write};

fn main() {
    let stdin = std::io::stdin();
    let mut out = std::io::stdout().lock();
    let mut st = State::default();
    for line in stdin.lock().lines() {
        let Ok(line) = line else { break };
        let (next, reply) = step_line(&st, &line);
        if let Some(n) = next {
            st = n;
        }
        writeln!(out, "{reply}").unwrap();
        out.flush().unwrap();
    }
}
