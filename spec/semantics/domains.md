# D1.1 — Common Mathematical Domains (Proposal for Designer Approval)

Status: **PROPOSED — GATE D1.1 (awaiting Designer approval)**  
Layer: **Common Mathematical Domains** (shared foundation beneath L1–L4; depends only on [`constitution.md`](constitution.md)).  
Unresolved semantic decisions required to freeze D1.1 (`S4`, `S9`) are tracked in [`open-decisions.md`](open-decisions.md) and summarized in §6 below.

---

## 1. Disjoint Identity Domains & Derived Hierarchy

### 1.1 Primitive vs. Structured Cross-Layer Identities

Under **Mathematical Minimality** (D0 §6), D1.1 defines only identities shared across multiple layers. Layer-local identities (`EvId` in L1, `BindingId` in L3, `WorkerId`/`RequestId`/`Epoch` in L4) remain in their owning layer.

**Primitive atomic identity domains** — pairwise disjoint, countably infinite sets with decidable equality (`=`), carrying no inherent arithmetic or authority:
- $U$ (`UserId`) — logical user principals.
- $O$ (`ObjectId`) — immutable external data objects.
- $\mathrm{Name}, \mathrm{Version}$ — non-empty canonical strings (`§3.1`) identifying definitions.

**Structured composite identity domains** — equality is structural on components:

$$\begin{aligned}
X &:= U \times \mathbb{N}^+_{\mathrm{list}} && \text{(Execution identity, } \mathrm{ExecId}\text{; } \mathbb{N}^+_{\mathrm{list}} = \text{non-empty lists } [n_1, \dots, n_k],\; k \ge 1,\; n_i \in \mathbb{N}\text{)} \\
P &:= U \sqcup X && \text{(Logical Principal, } \mathrm{Principal}\text{)} \\
I &:= P \times \mathbb{N} && \text{(Interaction identity, } \mathrm{IxId}\text{; } \mathrm{owner}(p, n) := p,\; \mathrm{seq}(p, n) := n\text{)} \\
K &:= \mathrm{Name} \times \mathrm{Version} && \text{(Definition key, } \mathrm{DefKey}\text{)}
\end{aligned}$$

### 1.2 Derived Execution Hierarchy (`DERIVE`)

Parentage, root ownership, creation interaction, and subtrees are **pure mathematical projections of $X$**, never independent state:

For $x = (u, [n_1, \dots, n_k]) \in X$ ($k \ge 1$):

$$\begin{aligned}
\mathrm{root}(x) &:= u \in U \\
\mathrm{parent}(x) &:= \begin{cases} \mathrm{inl}(u) & \text{if } k = 1 \\ \mathrm{inr}(u, [n_1, \dots, n_{k-1}]) & \text{if } k > 1 \end{cases} \in P \\
\mathrm{creation}(x) &:= (\mathrm{parent}(x), n_k) \in I \\
\mathrm{child}(p, n) &:= \begin{cases} (u, [n]) & \text{if } p = \mathrm{inl}(u) \\ (u, \pi \mathbin{+\!+} [n]) & \text{if } p = \mathrm{inr}(u, \pi) \end{cases} \in X \\
\mathrm{ancestor}(x, y) &:\iff x.u = y.u \land x.\pi \prec_{\mathrm{prefix}} y.\pi \\
\mathrm{subtree}(x, y) &:\iff x.u = y.u \land x.\pi \preceq_{\mathrm{prefix}} y.\pi
\end{aligned}$$

### 1.3 Property Separation

- **Definitional properties:**
  - Atomic domains $U, O, \mathrm{Name}, \mathrm{Version}$ are pairwise disjoint with decidable equality.
  - Every $x = (u, \pi) \in X$ has $|\pi| \ge 1$ (`path ≠ []`).
  - `parent`, `creation`, `child`, `root`, `ancestor`, `subtree` are total pure functions on $X$ / $P \times \mathbb{N}$.
- **State invariants (enforced in L1–L3, not baked into $X$ or $I$):**
  - Every allocated interaction $(p, n)$ satisfies $n < \mathrm{ctr}(p)$.
  - Every created execution $x \in \mathrm{dom}(X_\Sigma)$ has $\mathrm{creation}(x)$ allocated and, if $|x.\pi| > 1$, $\mathrm{parent}(x) \in \mathrm{dom}(X_\Sigma)$.
- **Transition obligations (D2):**
  - Per-principal counters $\mathrm{ctr}(p)$ advance monotonically; allocated identities ($X, I, O$) are never reused.
- **Derived theorems (pure algebra on $X$ and $I$):**
  1. **Creation bijection:** $\mathrm{creation}(\mathrm{child}(p, n)) = (p, n)$ and $\mathrm{child}(\mathrm{parent}(x), \mathrm{last}(x.\pi)) = x$.
  2. **Injectivity:** $\mathrm{creation}(x) = \mathrm{creation}(y) \implies x = y$ and $\mathrm{child}(p_1, n_1) = \mathrm{child}(p_2, n_2) \implies (p_1, n_1) = (p_2, n_2)$.
  3. **Rooted acyclicity:** $\neg\mathrm{ancestor}(x, x)$; iterating $\mathrm{parent}$ reaches $\mathrm{inl}(\mathrm{root}(x))$ in exactly $|x.\pi|$ steps.
  4. **Subtree disjointness:** Distinct roots ($x.u \ne y.u$) have disjoint subtrees; incomparable paths have disjoint subtrees.

### 1.4 Examples and Non-Examples

- **Example (valid chain):** User $u_1$ allocates interaction $(\mathrm{inl}(u_1), 0)$ creating root execution $x_1 = (u_1, [0])$. Then $\mathrm{parent}(x_1) = \mathrm{inl}(u_1)$, $\mathrm{creation}(x_1) = (\mathrm{inl}(u_1), 0)$. Execution $x_1$ allocates $(\mathrm{inr}(x_1), 3)$ creating $x_2 = (u_1, [0, 3])$; then $\mathrm{parent}(x_2) = \mathrm{inr}(x_1)$, $\mathrm{creation}(x_2) = (\mathrm{inr}(x_1), 3)$, and $\mathrm{ancestor}(x_1, x_2)$ holds.
- **Non-example (rejected malformed path):** $(u_1, [])$ is **not** an element of $X$. In historical `Types.lean:18-45` (`6593c1d`), `path : List Nat` permitted `⟨u₁, []⟩`, causing `ExecId.creation ⟨u₁, []⟩ = ⟨.user u₁, 0⟩ = ExecId.creation ⟨u₁, [0]⟩` — breaking injectivity of `creation`.
- **Non-example (authority confusion):** Possessing the value encoding of $x_2$ or $(\mathrm{inr}(x_1), 3)$ inside an agent's data confers zero send, control, or settlement authority.

---

## 2. Equality and Physical Hash Witnesses

### 2.1 Three Equality Planes

1. **Nominal equality ($=$ on $U, O, K$):** Two distinct object identities $o_1 \ne o_2$ are never equal as identities even if their stored bytes/values are identical.
2. **Canonical structural equality ($=_V$ on $V$, $=_{\mathrm{syn}}$ on $\mathcal{T}$, and content equality on definitions in D1.4):** Determined solely by canonical mathematical structure (e.g., map key order is not part of $V$ equality).
3. **Physical cryptographic digests (`ELIMINATE` from logical identity):** A hash function $\mathrm{Hash} : \mathrm{Bytes} \to \mathrm{Digest}$ is **not** a primitive of the logical calculus. It is an implementation/wire witness over canonical serialization (`encode(a) = encode(b) ⇒ Hash(encode(a)) = Hash(encode(b))`). Collision resistance is an explicit `ASSUMED` / `CONTRACT` boundary in implementation layers, never a logical axiom.

### 2.2 Property Separation

- **Definitional properties:** Decidable equality exists on every identity domain and on $V$.
- **State invariants:** Immutable maps keyed by nominal identity ($O \rightharpoonup \mathrm{Content}$, $K \rightharpoonup \mathrm{Def}$) preserve content stability (D0 Law 1).
- **Transition obligations:** Equality checks in logical semantics compare canonical structures/identities; concrete runtimes using hash indexes MUST preserve canonical equality under collision-resistance contracts.
- **Derived theorems:** Canonical serialization $\mathrm{encode}$ is injective on $V$ ($\mathrm{encode}(v_1) = \mathrm{encode}(v_2) \iff v_1 =_V v_2$).

### 2.3 Examples and Non-Examples

- **Example:** `Map({"a": 1, "b": 2}) =_V Map({"b": 2, "a": 1})`. Both denote the exact same finite partial map and serialize to identical RFC 8785 canonical JSON.
- **Non-example:** Replacing definition content equality $d_1 = d_2$ with `d1.defHash = d2.defHash` (as in pre-v4 `Core.lean:35-36`, `AF9`) is forbidden: two distinct definitions whose hashes collide, or two values differing in fields omitted from a hash, would be conflated.

---

## 3. Canonical `Value` ($V$) and Structural References (`Refs`)

### 3.1 Mathematical Carrier

$$V ::= \mathrm{Null} \mid \mathrm{Bool}(\mathbb{B}) \mid \mathrm{Num}(\mathcal{N}) \mid \mathrm{Str}(\mathcal{S}) \mid \mathrm{List}(V^*) \mid \mathrm{Map}(\mathcal{S} \rightharpoonup_{\mathrm{fin}} V) \mid \mathrm{Ref}(O) \;\; [\,\text{subject to } \mathbf{S9a}\,]$$

- $\mathcal{S}$: finite sequences of Unicode scalar values (NFC-canonicalization scope subject to **S9b**).
- $\mathcal{N}$: finite deterministic numeric domain excluding `NaN` and $\pm\infty$ (exact domain subject to **S9b**).
- $\mathrm{Map}(\mathcal{S} \rightharpoonup_{\mathrm{fin}} V)$: finite partial map with unique keys and order-independent equality.
- Binary blobs are **never** inline in $V$; binary data is stored as an immutable object and referenced via $\mathrm{Ref}(O)$.
- Wire serialization MUST keep $\mathrm{Ref}(O)$ syntactically disjoint from ordinary user $\mathrm{Map}$ values (no user-constructed JSON map may collide with or forge a $\mathrm{Ref}(O)$).

### 3.2 Structural Reference Extraction (`Refs` — `DERIVE`)

$$\begin{aligned}
\mathrm{Refs} &: V \to \mathcal{P}_{\mathrm{fin}}(O) \\
\mathrm{Refs}(\mathrm{Ref}(o)) &:= \{o\} \\
\mathrm{Refs}(\mathrm{List}([v_1, \dots, v_n])) &:= \bigcup_{i=1}^n \mathrm{Refs}(v_i) \\
\mathrm{Refs}(\mathrm{Map}(m)) &:= \bigcup_{k \in \mathrm{dom}(m)} \mathrm{Refs}(m(k)) \\
\mathrm{Refs}(v) &:= \varnothing \quad \text{for } v \in \{\mathrm{Null}, \mathrm{Bool}(\cdot), \mathrm{Num}(\cdot), \mathrm{Str}(\cdot)\}
\end{aligned}$$

Lifted pointwise to finite collections/structures of values: $\mathrm{Refs}(C) := \bigcup_{v \in C} \mathrm{Refs}(v)$.

### 3.3 Property Separation

- **Definitional properties:** $V$ is inductively well-founded (finite trees); $\mathrm{Map}$ has no duplicate keys; $\mathrm{Ref}(O)$ is disjoint from all other constructors; $\mathrm{Refs}$ is total, finite, and computable.
- **State invariants (in L3):** Every $\mathrm{Ref}(o)$ appearing in a designated retention root points to an existing object $o \in \mathrm{dom}(\mathrm{Objects}_\Sigma)$.
- **Transition obligations:** Any operation admitting a value $v$ into a designated retention root MUST ensure $\mathrm{Refs}(v) \subseteq \mathrm{dom}(\mathrm{Objects}_\Sigma)$ (or reject).
- **Derived theorems:**
  1. $\mathrm{Refs}(v)$ is finite for every $v \in V$.
  2. Serialization invariance: $\mathrm{Refs}(\mathrm{decode}(\mathrm{encode}(v))) = \mathrm{Refs}(v)$.
  3. Monotonicity over sub-values: if $v'$ occurs inside $v$, then $\mathrm{Refs}(v') \subseteq \mathrm{Refs}(v)$.

### 3.4 Examples and Non-Examples

- **Example:** For $v = \mathrm{Map}(\{\text{"img"} \mapsto \mathrm{Ref}(o_1), \text{"items"} \mapsto \mathrm{List}([\mathrm{Ref}(o_2), \mathrm{Str}(\text{"ok"})])\})$, $\mathrm{Refs}(v) = \{o_1, o_2\}$.
- **Non-example (plain string is not a reference):** For $v = \mathrm{Map}(\{\text{"obj"} \mapsto \mathrm{Str}(\text{"o\_1"})\})$, $\mathrm{Refs}(v) = \varnothing$. Mentioning an object ID string does not retain the object.
- **Non-example (map collision):** A wire encoding that serializes $\mathrm{Ref}(o)$ as `{"$ref": "o_1"}` without an escape/disjointness rule would either misclassify an ordinary user JSON map containing `"$ref"` as a live object reference (breaking referential integrity on non-existent `"o_1"`) or allow forging references. Wire encoding in `spec/types/` MUST enforce disjointness.
- **Non-example (non-finite numbers):** `NaN`, `+Infinity`, `-Infinity` are **not** elements of $V$.

---

## 4. Schema ($\mathcal{T}$, Denotation $\llbracket s \rrbracket \subseteq V$)

### 4.1 Mathematical Carrier and Semantics

A **Schema** $s \in \mathcal{T}$ is an element of a finite, decidable syntactic type language equipped with a total denotation function:

$$\llbracket \cdot \rrbracket : \mathcal{T} \to \mathcal{P}(V), \qquad v \models s :\iff v \in \llbracket s \rrbracket$$

Minimal core constructors of $\mathcal{T}$:

$$\begin{aligned}
\mathcal{T} ::=\; &\mathrm{Any} \mid \mathrm{Never} \mid \mathrm{Null} \mid \mathrm{Bool} \mid \mathrm{Num} \mid \mathrm{Str} \mid \mathrm{Ref} \\
&\mid \mathrm{Lit}(v) \mid \mathrm{List}(s) \mid \mathrm{Record}(\mathrm{req} : \mathcal{S} \rightharpoonup_{\mathrm{fin}} \mathcal{T},\; \mathrm{opt} : \mathcal{S} \rightharpoonup_{\mathrm{fin}} \mathcal{T},\; \mathrm{open} : \mathbb{B}) \\
&\mid \mathrm{Union}(s_1, \dots, s_m) \quad (m \ge 1)
\end{aligned}$$

with $\mathrm{dom}(\mathrm{req}) \cap \mathrm{dom}(\mathrm{opt}) = \varnothing$ (definitional well-formedness of `Record`), and standard inductive denotation:
- $\llbracket \mathrm{Any} \rrbracket = V$, $\llbracket \mathrm{Never} \rrbracket = \varnothing$, $\llbracket \mathrm{Lit}(v) \rrbracket = \{v\}$, $\llbracket \mathrm{Ref} \rrbracket = \{\mathrm{Ref}(o) \mid o \in O\}$.
- $v \models \mathrm{List}(s) \iff v = \mathrm{List}([v_1, \dots, v_n]) \land \forall i,\; v_i \models s$.
- $v \models \mathrm{Record}(\mathrm{req}, \mathrm{opt}, \mathrm{open}) \iff v = \mathrm{Map}(m) \land (\forall k \in \mathrm{dom}(\mathrm{req}),\; k \in \mathrm{dom}(m) \land m(k) \models \mathrm{req}(k)) \land (\forall k \in \mathrm{dom}(m) \cap \mathrm{dom}(\mathrm{opt}),\; m(k) \models \mathrm{opt}(k)) \land (\neg\mathrm{open} \implies \mathrm{dom}(m) \subseteq \mathrm{dom}(\mathrm{req}) \cup \mathrm{dom}(\mathrm{opt}))$.
- $\llbracket \mathrm{Union}(s_1, \dots, s_m) \rrbracket = \bigcup_{i=1}^m \llbracket s_i \rrbracket$.

*(Concrete surface schema formats such as a JSON Schema subset refine $\mathcal{T}$ via a total deterministic parser; UI metadata such as descriptions/labels does not alter $\llbracket s \rrbracket$.)*

### 4.2 Two Distinct Relations on $\mathcal{T}$

1. **Syntactic schema equality ($s_1 =_{\mathrm{syn}} s_2$):** Used in definition content equality (D1.4). Two schemas with different syntax are distinct definitions even if they denote the same set.
2. **Semantic entailment / subtyping ($s_1 \sqsubseteq s_2 :\iff \llbracket s_1 \rrbracket \subseteq \llbracket s_2 \rrbracket$):** Hook consumed by D1.5 interface compatibility (`Compatible`). Exact compatibility rule for 0.0.2 is subject to **S9c**.

### 4.3 Property Separation

- **Definitional properties:** $\mathcal{T}$ is finite and inductive; `Record` has disjoint `req` and `opt` domains; $v \models s$ is total and decidable.
- **State invariants (L3):** Every frozen configuration satisfies its definition's config schema ($c \models s_{\mathrm{cfg}}$).
- **Transition obligations (D2):** Definition registration rejects ill-formed schemas (`G-reg-4`); creation validates config and input against schemas; outputs/payloads satisfy declared schemas where required.
- **Derived theorems:**
  1. Decidability: for every $v \in V, s \in \mathcal{T}$, $v \models s$ is decidable.
  2. Subtyping soundness: $s_1 \sqsubseteq s_2 \land v \models s_1 \implies v \models s_2$.
  3. Reference isolation: $\llbracket \mathrm{Ref} \rrbracket \cap \llbracket \mathrm{Str} \rrbracket = \varnothing$ and $\llbracket \mathrm{Ref} \rrbracket \cap \llbracket \mathrm{Record}(\cdot) \rrbracket = \varnothing$.

### 4.4 Examples and Non-Examples

- **Example:** `Record(req={"url": Str}, opt={"timeout": Num}, open=false)` accepts `Map({"url": "https://a"})` and `Map({"url": "https://a", "timeout": 5})`, and rejects `Map({"url": "https://a", "extra": true})` and `Map({"timeout": 5})`.
- **Non-example (absent key vs. `Null` in `Record`):** Under `opt={"timeout": Num}`, `Map({"url": "https://a"})` satisfies the schema, whereas `Map({"url": "https://a", "timeout": Null})` does **not** unless the field schema is `Union(Num, Null)`. *(Exposes a real ambiguity between `types.md:12` wire headers vs. user payload maps!)*
- **Non-example (key-list-only schema):** Pre-v4 `Core.lean:42,101` modeled `schema : List Nat` (allowed keys only), accepting `Map({"timeout": "not-a-number"})` and missing required keys — invalid under $\mathcal{T}$.

---

## 5. Retention Root Taxonomy (Cross-Layer Interface)

To enforce D0 Law 7 (*"Every object referenced by a designated retention root must exist. Garbage collection must preserve this property."*) without circular dependencies on L1–L4 state types, D1.1 defines a **three-way root partition interface**:

1. **Live operational roots — $\mathrm{Roots}_{\mathrm{live}}(\Sigma) \subseteq V$:** Value-bearing positions belonging to active/open system execution (live agent contexts, unread queued events, live/ready unconsumed `EffectRef` results and observations, committed open intents, frozen configurations/environments of non-ended executions).
2. **Durable / pinned roots — $\mathrm{Roots}_{\mathrm{durable}}(\Sigma) \subseteq V$ and explicit external $\mathrm{Pins}(\Sigma) \subseteq O$:** Value-bearing positions retained beyond active execution (exact membership of ended/archived execution records, protocol receipts, saved profiles, and definition defaults is subject to **S4**).
3. **Ghost / proof-only history — $\mathrm{Roots}_{\mathrm{ghost}}(\Sigma)$:** Proof devices (such as historical finished-interaction outcomes kept only for causal theorems) that **MUST NEVER** contribute to retention.

### 5.1 Derived Retained Set (`DERIVE` — eliminates normative `holders`/`retainCount`)

$$\mathrm{Retained}(\Sigma) := \mathrm{Refs}\!\left(\mathrm{Roots}_{\mathrm{live}}(\Sigma) \cup \mathrm{Roots}_{\mathrm{durable}}(\Sigma)\right) \cup \mathrm{Pins}(\Sigma)$$

Each higher layer (`D1.2`–`D1.6`) declares which of its state components contribute to $\mathrm{Roots}_{\mathrm{live}}$, $\mathrm{Roots}_{\mathrm{durable}}$, or $\mathrm{Roots}_{\mathrm{ghost}}$; D1.1 fixes the composition law above.

### 5.2 Property Separation

- **Definitional properties:** $\mathrm{Retained}(\Sigma)$ is a pure derived set determined solely by $\mathrm{Roots}_{\mathrm{live}}$, $\mathrm{Roots}_{\mathrm{durable}}$, and $\mathrm{Pins}$; $\mathrm{Roots}_{\mathrm{ghost}}$ is excluded by construction.
- **State invariant (D0 Law 7 — Referential Integrity):**
  $$\mathrm{Retained}(\Sigma) \subseteq \mathrm{dom}(\mathrm{Objects}_\Sigma)$$
- **Transition obligations (D2):**
  - No transition introduces $o \in \mathrm{Retained}(\Sigma') \setminus \mathrm{Retained}(\Sigma)$ unless $o \in \mathrm{dom}(\mathrm{Objects}_\Sigma)$ (or creates $o$ atomically in the same transaction).
  - Object garbage collection may delete $o$ only when $o \notin \mathrm{Retained}(\Sigma)$.
- **Derived theorems:**
  - *Refcount refinement:* Any engine maintaining an integer count `retain[o]` as an optimization preserves D0 Law 7 if `retain[o] = 0 ⇒ o ∉ Retained(Σ)`.
  - *Ghost irrelevance:* Adding or pruning ghost proof history never alters $\mathrm{Retained}(\Sigma)$ or GC admissibility.

### 5.3 Examples and Non-Examples (Small Illustrative Trace)

- **Example trace (ref end ≠ object deletion, `G-ret-4`):**
  1. Agent $x$ receives completion carrying $\mathrm{Ref}(o_1)$ (`Ready` result $\in \mathrm{Roots}_{\mathrm{live}}$), so $o_1 \in \mathrm{Retained}(\Sigma_1)$.
  2. Agent $x$ consumes the result and stores $\mathrm{Ref}(o_1)$ in its context data $D_x$ (`Finished` interaction moves to $\mathrm{Roots}_{\mathrm{ghost}}$, while $D_x \in \mathrm{Roots}_{\mathrm{live}}$). Thus $o_1 \in \mathrm{Retained}(\Sigma_2)$ still holds; GC of $o_1$ is forbidden.
  3. Agent $x$ overwrites $D_x$ removing $\mathrm{Ref}(o_1)$, and no other live/durable root or pin references $o_1$. Even though the finished interaction record in $\mathrm{Roots}_{\mathrm{ghost}}$ still mentions $\mathrm{Ref}(o_1)$, $o_1 \notin \mathrm{Retained}(\Sigma_3)$, so GC of $o_1$ is now admissible.
- **Non-example (decoupled `holders` bookkeeping):** Pre-v4 `Core.lean:81` stored an independent `holders : List (Nat × Nat)` updated manually by separate operations, allowing `holders` to diverge from actual `Ref(o)` occurrences in contexts and queues (`AF9`). Deriving `Retained(Σ)` structurally eliminates this entire bug class.

---

## 6. D1.1 Review Annex — Baseline Comparison, Classification & Gate Decisions

### 6.1 Comparison with Baseline (`6593c1d`) & Classifications

| Concept | Baseline Source (`6593c1d`) | Proposed Classification | Rationale |
|---|---|---|---|
| `UserId`, `Principal`, `IxId` | `formal/execution/core.md` §2; `formal/lean/Entelia/Model/Types.lean:24-33` | **`KEEP`** *(by reference)* | Sound disjoint principal and `(owner, n)` interaction identity structure. |
| `ExecId` | `Types.lean:18-21, 41-45`; `Core.lean` `restrict` (`AF9`) | **`CORRECT`** | Enforce non-empty path `List⁺(ℕ)` definitionally so `parent`/`creation` are total and injective (fixes `⟨u, []⟩` collision with `⟨u, [0]⟩`). |
| `Parent`, `Root`, `CreationIx`, `Subtree` | `core.md` §2; `Types.lean:36-45` | **`DERIVE`** | Pure functions of `ExecId`; zero independent hierarchy state. |
| `DefKey = Name × Version`, `ObjectId` | `Core.lean:70,79` (bare `Nat`); `guarantees.md` `G-reg-1`, `G-data-10` | **`NORMALIZE`** | Make nominal domains disjoint instead of overloading `Nat`. |
| `defHash`, `implHash` as logical identity | `Core.lean:35-36` (`AF9`) | **`ELIMINATE`** *(from logical model)* | Physical hashes are wire/storage witnesses, not logical identity. |
| Canonical `Value` (`V`) | `Types.lean` (abstract `V : Type`); `spec/types/types.md:7-16` | **`EXTEND`** | Concrete canonical algebraic value carrier with finite `Map` and explicit `Ref(O)`. |
| `Refs : V → 𝒫_fin(O)` | Absent in Lean (`Core.lean` used decoupled `holders`) | **`DERIVE`** | Total structural extraction over `V`. |
| `Schema` (`𝒯`, `⟦s⟧ ⊆ V`) | `Core.lean:42,101` (`List Nat` key list only) | **`CORRECT` / `EXTEND`** | Finite decidable type language with denotational semantics and subtyping hook. |
| `holders` / `retainCount` | `Core.lean:81`; `guarantees.md` `G-ret-2` | **`ELIMINATE` (normative) / `DERIVE` (`Retained(Σ)`)** | Replaced by structural `Retained(Σ)` over the root taxonomy; refcounting becomes an optional engine optimization. |
| `EvId`, `BindingId`, `WorkerId`, `RequestId`, `Epoch` | Mixed across `Types.lean`, `Core.lean`, `types.md` | **`NORMALIZE` (layer placement)** | Kept in their owning layers (`D1.2`, `D1.5`, `D1.6`) rather than D1.1 to preserve minimality and acyclic layering. |

### 6.2 Unresolved Semantic Decisions Required to Freeze Gate D1.1

*(Tracked outside normative text in [`open-decisions.md`](open-decisions.md); designer approval required before freezing D1.1.)*

1. **`S9a` — Typed References in `Value`:**
   - **Option A (Recommended under Minimality):** Only `Ref(O)` (`ObjectRef`) is a primitive constructor of $V$; `FileRef` and `InteractionRef` are **derived** as schema-typed `Record`s (neither participates in structural object GC, and `InteractionRef` never confers authority).
   - **Option B:** `FileRef` and `InteractionRef` are also disjoint primitive constructors of $V$ (prevents structural overlap with arbitrary user maps without schemas, at the cost of extra wire tags and `Value` constructors).
2. **`S9b` — Numeric Domain $\mathcal{N}$ and String Normalization $\mathcal{S}$:**
   - **Numeric Option 1 (Recommended — RFC 8785 / JSON alignment):** $\mathcal{N}$ is finite IEEE-754 double-precision numbers (excluding `NaN`, $\pm\infty$) with `-0 = 0` and integer-valued floats equal to integers (`1.0 = 1`), matching RFC 8785 canonicalization; integers $> 2^{53}-1$ are represented as strings (`types.md:10`).
   - **Numeric Option 2 (Split exact integers + finite floats):** Distinct `Int(ℤ)` and `Float(𝔽_fin)` constructors (`1 ≠ 1.0`, exact arbitrary-precision integers).
   - **Numeric Option 3 (Integers-only in logical core):** $\mathcal{N} = \mathbb{Z}$ (or bounded 53-bit integers), with non-integer decimals represented as strings/schemas.
   - **Unicode Option 1 (Recommended):** $\mathcal{S}$ consists of NFC-normalized Unicode scalar strings definitionally (so canonically equivalent strings are equal in $V$ everywhere, not only during hashing).
   - **Unicode Option 2:** $\mathcal{S}$ is arbitrary UTF-8 scalar strings; NFC normalization occurs only during wire hashing (two visually identical strings could be unequal in $V$ yet hash identically).
3. **`S9c` — Schema Compatibility Relation (Hook for D1.5):**
   - **Option A (Recommended):** Decidable syntactic structural subtyping $s_1 \le_{\mathrm{sub}} s_2$ proved sound for $\llbracket s_1 \rrbracket \subseteq \llbracket s_2 \rrbracket$ (e.g., narrower union, extra required/optional fields when target record is open, covariant list/record fields).
   - **Option B:** Exact syntactic schema equality ($s_1 =_{\mathrm{syn}} s_2$) for 0.0.2 (simplest, strictest; prevents compatible schema evolution without new linking rules).
   - **Option C:** Full semantic subset $\llbracket s_1 \rrbracket \subseteq \llbracket s_2 \rrbracket$ directly (expressive, requires proving decidability over $\mathcal{T}$).
4. **`S4` — Retention Root Membership ($\mathrm{Roots}_{\mathrm{durable}}(\Sigma)$):**
   - **S4a (Ended/archived executions):** (A) Ended executions leave $\mathrm{Roots}_{\mathrm{live}}$ and do **not** retain objects unless explicitly pinned (`Pins`), vs. (B) Archived ended execution records stay in $\mathrm{Roots}_{\mathrm{durable}}$ until explicit retention cleanup (`G-ret-9`).
   - **S4b (Protocol receipts):** (A) Receipts store canonical content/digests without pinning referenced objects (recommended — avoids receipts indefinitely blocking object GC), vs. (B) Receipts belong to $\mathrm{Roots}_{\mathrm{durable}}$ until receipt expiry.
   - **S4c (Definition defaults & saved profiles):** (A) Definition defaults and saved profiles MAY contain `Ref(O)` and therefore belong to $\mathrm{Roots}_{\mathrm{durable}}$ while non-retired/active, vs. (B) Definition defaults and saved profiles are pure configuration values **forbidding `Ref(O)`** ($\mathrm{Refs}(v) = \varnothing$ enforced at registration/save), keeping `Registry` independent of `Objects`.
