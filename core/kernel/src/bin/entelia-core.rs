//! The Core over JSON lines, the same protocol as the Lean Core oracle (`reference/runtime/kernel/CoreMain.lean`).
use entelia_kernel::core::{core_line, CoreState};
use std::io::{BufRead, Write};

fn main() {
    let mut out = std::io::stdout().lock();
    let mut st = CoreState::default();
    for line in std::io::stdin().lock().lines() {
        let Ok(line) = line else { break };
        let (next, reply) = core_line(&st, &line);
        if let Some(n) = next {
            st = n;
        }
        writeln!(out, "{reply}").unwrap();
        out.flush().unwrap();
    }
}
