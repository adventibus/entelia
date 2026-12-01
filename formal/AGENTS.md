# Formalization Authority and Semantic Integrity

This document governs **all agents working in this repository**—including specification, formalization
(Lean, TLA+), oracle, kernel, engine, store, SDK, runtime, and review agents—both inside and outside
`formal/`.

---

## 1. Source of Truth

Designer-approved normative specifications in `spec/semantics/` define the intended semantics of Entelia.
Lean definitions, TLA+ models, executable oracles, Rust implementations, Python/TypeScript/Rust SDKs,
tests, differential harnesses, mutation suites, and existing proofs are subordinate to those specifications.

An existing proof, a passing build, a passing differential test, a high mutation score, or an existing
implementation is **not** evidence that a semantic decision is correct.

See `spec/semantics/baseline-inventory.md` for the non-normative classification of historical,
superseded, and legacy artifacts.

---

## 2. Authority Boundary

Agents may propose semantic decisions, draft candidate specifications, construct formal definitions,
prove theorems, improve proof structure, and implement approved semantics.

**Agents never approve their own semantic decisions.**

An agent MUST NOT, without explicit designer approval:

- Change the meaning of a canonical object, identity domain, or lifecycle state.
- Add, remove, or alter an allowed observable behavior, refusal reason, or outcome.
- Resolve an unresolved semantic decision by introducing an implementation or formalization default.
- Strengthen a precondition to make a theorem easier to prove.
- Weaken a guarantee, invariant, postcondition, frame condition, or theorem statement.
- Introduce an assumption or guard that substitutes for a required guarantee.
- Weaken or alter semantics indirectly through changes to:
  - initial states or reachability definitions;
  - definitions of validity or authorization;
  - fairness or progress assumptions;
  - equality or abstraction relations;
  - refinement projections;
  - axioms or trusted assumptions.
- Define a specification predicate (such as `Legal`, `Admissible`, `Valid`, or `Pre_op`) in terms of the
  implementation or guard it is intended to verify.
- Remove or alter a required execution trace or weaken a forbidden trace.
- Shift a trust boundary or reclassify an engine guarantee as a host, provider, or store contract.
- Modify an approved document in `spec/semantics/` to match existing proofs or code.

**Preservation of meaning in formal refactoring:** Any change to a formal definition (in Lean, TLA+, or an
executable oracle) MUST preserve its approved normative meaning, even when the normative document itself
remains unchanged.

**Mathematical minimality and model complexity discipline:**
- Do not introduce a new primitive object, independent state variable, transition rule, or assumption without
  explicitly identifying the semantic necessity it addresses and showing why it cannot be faithfully derived
  (`DERIVE`) or eliminated (`ELIMINATE`).
- Do not assume that every concept in historical baselines or architectural prose must become an independent
  primitive in D1.
- Never obtain apparent simplicity through opaque predicates, hidden assumptions, weakened semantics, or
  relocated complexity.
- Separate definitional properties, state invariants, transition obligations, and derived theorems explicitly;
  never disguise required guarantees as definitions or assumptions.

---

## 3. Proof and Verification Failure Protocol

When a theorem cannot be proved or a verification check fails, classify the failure as one of:

1. **Proof engineering problem** — the statement holds under the approved semantics, and only the proof
   script or helper lemmas need work.
2. **Incomplete formalization** — the Lean/TLA+ encoding omits or mis-encodes part of the approved
   specification.
3. **Counterexample to the theorem** — an explicit valid run under the approved semantics violates the
   stated theorem.
4. **Inconsistency in the approved semantics** — two approved normative requirements contradict each other.
5. **Unresolved semantic decision** — the approved specification does not yet determine the outcome.
6. **Unresolved / unclassifiable failure** — the failure cannot yet be reliably placed into cases 1–5.

**Critical rule:** *Failure to prove a statement is not itself a counterexample.* If a failure cannot be
reliably classified, report it as **unresolved** rather than guessing a classification or altering definitions.

Only cases 1 and 2 may be resolved autonomously without changing `spec/semantics/` (while strictly
preserving approved normative meaning). For cases 3, 4, 5, and 6, STOP and report to the designer:

- the smallest concrete counterexample or failing obligation;
- the exact affected specifications and guarantee IDs;
- the competing resolutions (distinguishing semantic decisions from formalization choices);
- the observable consequences of each resolution.

Never silently resolve cases 3–6 by adding ad-hoc guards, hidden assumptions, weakened propositions,
restricted initial states, altered projections, or excluded cases.

---

## 4. Verification Discipline

- A green build is necessary but never sufficient for acceptance.
- Evaluate **safety**, **operational completeness**, **refinement**, **liveness**, and **external
  contracts** separately. Never conflate `PROVED`, `MODEL_CHECKED`, `TESTED`, and `ASSUMED`.
- Every formalized operation must identify its normative source in `spec/semantics/` (inputs, authority,
  legal/admissible outcomes, postconditions, frame conditions, and required/forbidden traces).
- Classify each mutation objectively as:
  1. a real guarantee violation;
  2. an observable operation result change;
  3. a difference reachable only in unreachable states; or
  4. semantically equivalent.
  Do not invent artificial theorems solely to maximize a mutation score.
- Model-checking and differential/property-testing results must state their exact bounds, abstractions,
  and assumptions, and must never be presented as unrestricted proofs.

---

## 5. Change Control

- Approved normative documents in `spec/semantics/` are frozen independently of formalization and
  implementation work, gated sequentially (`D0 → D1.1–D1.6 → D2 → R → E → C → X`).
- Unresolved semantic decisions and open formalization choices are kept outside approved normative text
  (in `spec/semantics/open-decisions.md`).
- Any proposed modification to a frozen `spec/semantics/` document must be presented as a separate
  semantic change proposal identifying compatibility impact, affected domains/operations, and affected
  guarantees, and awaits explicit designer approval.
- Reviewers verify correspondence directly against approved `spec/semantics/` specifications and actual
  formal definitions/theorem statements—never solely against a builder's summary report.
