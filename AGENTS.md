# Working on entelia 0.0.2

- **Semantic authority and governance:** All agents working in this repository (specification,
  formalization, oracle, Rust kernel/Core, engine, SDK, runtime, and review agents) are bound by
  `formal/AGENTS.md`.
- **Source of truth:** Designer-approved normative specifications in `spec/semantics/` define intended
  semantics. Historical, superseded, and legacy artifacts listed in `spec/semantics/baseline-inventory.md`
  carry zero normative authority.
- **Frozen baseline:** Existing code, proofs, tests, and models (`formal/lean/`, `formal/tla/`,
  `core/kernel/`, `reference/`) are preserved as non-normative baseline evidence and MUST NOT be edited
  to introduce or resolve semantic decisions ahead of approved `spec/semantics/` gates.
- Plans: `docs/plans/0.0.2.md`.
