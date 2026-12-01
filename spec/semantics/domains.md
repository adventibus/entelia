# D1.1 — Common Mathematical Domains

Status: **APPROVED — GATE D1.1 AMENDMENT 1 (Unified Execution Identity `X = ℕ*`, `ρ = []`)**  
Layer: **Common Mathematical Domains** (shared foundation beneath L1–L4; depends only on [`constitution.md`](constitution.md)).  
Review rationale, baseline comparison (`6593c1d`), Amendment 1 notes, and examples/non-examples live in [`annex/d1.1-domains-review.md`](annex/d1.1-domains-review.md).

D1.1 defines four shared mathematical structures: **Identity**, **Value**, **Schema**, and **References**.

---

## 1. Identity

### 1.1 Cross-Layer Identity Domains

Layer-local identifiers (`EvId` in L1, `BindingId`/`ScopeId` in L3, `ActorId`/`WorkerId`/`RequestId`/`Epoch` in L4) live in their owning layers. Cross-layer domains are:

- **Typed atomic identity:** $O$ (`ObjectId`), a set equipped with decidable equality (`=`) and finite lossless byte representation (so `Ref(O)` satisfies the canonical wire encoding round-trip in §2.2), carrying no arithmetic structure or authority.
- **Name and Version:** $\mathrm{Name}, \mathrm{Version} \subseteq \mathcal{S}$ (non-empty strings; lexical normalization, grammar, and ordering belong to D1.4).
- **Composite structured identities** (structural equality):

$$\begin{aligned}
X &:= \mathbb{N}^* && \text{(Execution identity, } \mathrm{ExecId}\text{: finite lists } [n_1, \dots, n_k],\; k \ge 0,\; n_i \in \mathbb{N}\text{)} \\
\rho &:= [] \in X && \text{(Bootstrap root execution)} \\
I &:= X \times \mathbb{N} && \text{(Interaction identity, } \mathrm{IxId}\text{; } \mathrm{owner}(x, n) := x,\; \mathrm{seq}(x, n) := n\text{)} \\
K &:= \mathrm{Name} \times \mathrm{Version} && \text{(Definition key, } \mathrm{DefKey}\text{)}
\end{aligned}$$

*(No separate `UserId` or `Principal` primitive exists in the logical calculus; all logical participants—including Auth and User executions—are elements of $X$. External authentication identifiers live in L4 Auth/Runtime data.)*

Freshness is relative to an allocation history $H$: $\mathrm{fresh}(a, H) :\iff a \notin H$. Currently existing identities and historically allocated identities are distinct (e.g., a dead execution identity or deleted `ObjectId` is never reused). Concrete allocation mechanisms are defined in the owning domain operations (D2).

### 1.2 Derived Creation Provenance

Creation provenance is a pure projection of $X$, never independent state. It records **historical creation lineage** only—it does *not* by itself dictate liveness or authority subordination. For $x \in X$ and $n \in \mathbb{N}$:

$$\begin{aligned}
\mathrm{child}(x, n) &:= x \mathbin{+\!+} [n] \in X \setminus \{\rho\} \\
\mathrm{parent}([n_1, \dots, n_k]) &:= [n_1, \dots, n_{k-1}] \in X && (k \ge 1) \\
\mathrm{creation}([n_1, \dots, n_k]) &:= ([n_1, \dots, n_{k-1}],\; n_k) \in I && (k \ge 1) \\
\mathrm{ancestor}(x, y) &:\iff x \prec_{\mathrm{prefix}} y \\
\mathrm{lineage}(x, y) &:\iff x \preceq_{\mathrm{prefix}} y
\end{aligned}$$

### 1.3 Properties

- **Definitional:** $\rho = []$ is the unique root with no parent or creation interaction; `parent` and `creation` are total on $X \setminus \{\rho\}$ (`parent` is not injective: $\mathrm{parent}([0]) = \mathrm{parent}([1]) = \rho$); identity membership never confers authority.
- **Derived theorems (pure algebra):**
  1. **Identity-space bijection ($I \cong X \setminus \{\rho\}$):** $\mathrm{creation}(\mathrm{child}(x, n)) = (x, n)$ for all $(x, n) \in I$, and $\mathrm{child}(\mathrm{creation}(y)) = y$ for all $y \in X \setminus \{\rho\}$. Both `creation` and `child` are injective. *(Bijection on identity spaces does not imply every allocated interaction creates an execution.)*
  2. **Rooted acyclicity:** $\neg\mathrm{ancestor}(x, x)$; iterating `parent` from any $x \in X$ reaches $\rho$ in $|x|$ steps.
  3. **Disjoint incomparable lineages:** Prefix-incomparable execution identities have disjoint creation lineages.
- **State invariants & transition obligations (L1–L3, D2):** Allocated interactions $(x, n)$ satisfy $x \in \mathrm{Born}$ and $n < N(x)$; created non-root executions $y \in \mathrm{Born} \setminus \{\rho\}$ have $\mathrm{creation}(y)$ allocated and $\mathrm{parent}(y) \in \mathrm{Born}$; allocation histories grow monotonically and allocated identities are never reused.

---

## 2. Value

### 2.1 Mathematical Carrier

$$V \;=\; \mu T.\left( 1 + \mathbb{B} + \mathcal{N} + \mathcal{S} + T^* + (\mathcal{S} \rightharpoonup_{\mathrm{fin}} T) + O \right)$$

Written as an inductive data type:

$$V ::= \mathrm{Null} \mid \mathrm{Bool}(\mathbb{B}) \mid \mathrm{Num}(\mathcal{N}) \mid \mathrm{Str}(\mathcal{S}) \mid \mathrm{List}(V^*) \mid \mathrm{Map}(\mathcal{S} \rightharpoonup_{\mathrm{fin}} V) \mid \mathrm{Ref}(O)$$

- **Numeric domain:** $\mathcal{N} := \mathbb{F}_{64}^{\mathrm{finite}} / (-0 \sim 0)$ — finite IEEE-754 binary64 numbers excluding `NaN` and $\pm\infty$, identifying $-0$ with $+0$ (and `1.0` with `1`). Every value $n \in \mathcal{N}$ round-trips losslessly under canonical encoding ($\mathrm{decode}(\mathrm{encode}(\mathrm{Num}(n))) = \mathrm{Num}(n)$). Separately, wire decoders for text formats such as JSON MUST NOT silently round exact integer literals outside the safe exact integer range ($\pm(2^{53} - 1)$) or silently coerce them to strings; exact integers beyond safe binary64 precision are authored explicitly as `Str` values.
- **String domain:** $\mathcal{S} := \mathrm{UnicodeScalar}^*$ — general user strings preserve their Unicode scalar sequences verbatim (consistent with RFC 8785); identifier-specific normalization belongs to the owning identifier domain (e.g., `Name` in D1.4), never globally to $\mathcal{S}$.
- **Maps:** Finite partial maps $\mathcal{S} \rightharpoonup_{\mathrm{fin}} V$ with unique keys and order-independent equality.
- **Typed references:** Only $\mathrm{Ref}(O)$ (`ObjectRef`) is a primitive constructor of $V$, reflecting its distinct retention semantics. Binary data is never inline in $V$; it is referenced via $\mathrm{Ref}(O)$. `FileRef`, `InteractionRef`, and `ExecutionRef` are schema-typed `Map` values; `EventRef` and `EffectRef` are engine-managed logical resources.

### 2.2 Equality, Encoding Obligation, and Physical Digests

- **Canonical equality:** $v_1 =_V v_2$ is decidable structural equality on $V$ (map key order is irrelevant; $\mathrm{Ref}(O)$ is disjoint from all other constructors).
- **Wire encoding obligation (`spec/types/`):** Any canonical encoder $\mathrm{encode} : V \to \mathrm{Bytes}$ and partial decoder $\mathrm{decode} : \mathrm{Bytes} \rightharpoonup V$ MUST satisfy:
  $$\mathrm{decode}(\mathrm{encode}(v)) = v$$
  Wire encoding MUST keep $\mathrm{Ref}(O)$ syntactically disjoint from every ordinary user $\mathrm{Map}$ (e.g., via reserved-envelope escaping or tagged encoding).
- **Physical digests:** $\mathrm{Digest}(v) := \mathrm{Hash}(\mathrm{encode}(v))$ is an implementation lookup/integrity witness, **not** an equality relation:
  $$\mathrm{Hash}(\mathrm{encode}(a)) = \mathrm{Hash}(\mathrm{encode}(b)) \;\not\!\!\implies\; a = b$$
  Relying on digests for equality is an explicit cryptographic collision-resistance assumption, never a logical axiom.

### 2.3 Properties

- **Definitional:** $V$ is well-founded (finite trees); structural equality is decidable; $\mathrm{Ref}(o) \in V$ is purely syntactic ($\mathrm{Ref}(o) \in V \not\implies o \in \mathrm{dom}(\mathrm{Objects})$). Value validity, object existence, and access authority are strictly distinct.

---

## 3. Schema

### 3.1 Inductive Syntax and Denotation

$\mathcal{T}$ is an inductive language with finite syntax trees and decidable membership:

$$\begin{aligned}
\mathcal{T} ::=\; &\mathrm{Any} \mid \mathrm{Null} \mid \mathrm{Bool} \mid \mathrm{Num} \mid \mathrm{Str} \mid \mathrm{Ref} \mid \mathrm{Lit}(v) \\
&\mid \mathrm{List}(\mathcal{T}) \mid \mathrm{Record}(R : \mathcal{S} \rightharpoonup_{\mathrm{fin}} \mathcal{T},\; Q : \mathcal{S} \rightharpoonup_{\mathrm{fin}} \mathcal{T},\; b : \mathbb{B}) \mid \mathrm{Union}(\mathcal{T}^*)
\end{aligned}$$

with definitional well-formedness:
- On $\mathrm{Lit}(v)$: $\mathrm{Refs}(v) = \varnothing$ (schema literals contain no `ObjectRef`, keeping definitions decoupled from runtime objects).
- On $\mathrm{Record}(R, Q, b)$: $\mathrm{dom}(R) \cap \mathrm{dom}(Q) = \varnothing$ ($R$: required fields, $Q$: optional fields, $b$: open flag).

**Derived schemas (not primitives):**

$$\mathrm{Never} := \mathrm{Union}([]), \qquad \mathrm{Nullable}(s) := \mathrm{Union}([s, \mathrm{Null}]), \qquad \mathrm{Enum}(v_1, \dots, v_n) := \mathrm{Union}([\mathrm{Lit}(v_1), \dots, \mathrm{Lit}(v_n)])$$

**Denotational semantics** $\llbracket \cdot \rrbracket : \mathcal{T} \to \mathcal{P}(V)$, with $v \models s :\iff v \in \llbracket s \rrbracket$:
- $\llbracket \mathrm{Any} \rrbracket = V$
- $\llbracket \mathrm{Null} \rrbracket = \{\mathrm{Null}\}$
- $\llbracket \mathrm{Bool} \rrbracket = \{\mathrm{Bool}(b) \mid b \in \mathbb{B}\}$
- $\llbracket \mathrm{Num} \rrbracket = \{\mathrm{Num}(n) \mid n \in \mathcal{N}\}$
- $\llbracket \mathrm{Str} \rrbracket = \{\mathrm{Str}(s) \mid s \in \mathcal{S}\}$
- $\llbracket \mathrm{Ref} \rrbracket = \{\mathrm{Ref}(o) \mid o \in O\}$
- $\llbracket \mathrm{Lit}(v) \rrbracket = \{v\}$
- $v \models \mathrm{List}(s) \iff v = \mathrm{List}([v_1, \dots, v_n]) \land \forall i,\; v_i \models s$
- $v \models \mathrm{Record}(R, Q, b) \iff v = \mathrm{Map}(m) \land (\forall k \in \mathrm{dom}(R),\; k \in \mathrm{dom}(m) \land m(k) \models R(k)) \land (\forall k \in \mathrm{dom}(m) \cap \mathrm{dom}(Q),\; m(k) \models Q(k)) \land (\neg b \implies \mathrm{dom}(m) \subseteq \mathrm{dom}(R) \cup \mathrm{dom}(Q))$
- $\llbracket \mathrm{Union}([s_1, \dots, s_m]) \rrbracket = \bigcup_{i=1}^m \llbracket s_i \rrbracket$ (hence $\llbracket \mathrm{Never} \rrbracket = \varnothing$)

### 3.2 Relations on $\mathcal{T}$

- **Semantic subtyping:** $s \sqsubseteq t \;:\iff\; \llbracket s \rrbracket \subseteq \llbracket t \rrbracket$.
- **Syntactic equality ($=_{\mathrm{syn}}$) vs. semantic equivalence ($s \equiv t :\iff \llbracket s \rrbracket = \llbracket t \rrbracket$):** Both relations are well-defined; D1.4 decides which governs `Definition` equality, and D1.5 / Phase C defines any executable subtyping checker and its soundness/completeness obligations.

### 3.3 Properties

- **Definitional:** Finite syntax trees; $\mathrm{Refs}(v) = \varnothing$ on $\mathrm{Lit}(v)$; $\mathrm{dom}(R) \cap \mathrm{dom}(Q) = \varnothing$ on `Record`; total denotation $\llbracket \cdot \rrbracket$.
- **Derived theorems:** Membership $v \models s$ is decidable for all $v \in V, s \in \mathcal{T}$ (distinct from decidability of subtyping $s \sqsubseteq t$); $s \sqsubseteq t \land v \models s \implies v \models t$; $\llbracket \mathrm{Ref} \rrbracket$ is disjoint from $\llbracket \mathrm{Str} \rrbracket$ and $\llbracket \mathrm{Record}(\cdot) \rrbracket$.

---

## 4. References

### 4.1 Structural Reference Extraction

$$\begin{aligned}
\mathrm{Refs} &: V \to \mathcal{P}_{\mathrm{fin}}(O) \\
\mathrm{Refs}(\mathrm{Ref}(o)) &:= \{o\} \\
\mathrm{Refs}(\mathrm{List}(l)) &:= \bigcup_{v \in l} \mathrm{Refs}(v) \\
\mathrm{Refs}(\mathrm{Map}(m)) &:= \bigcup_{v \in \mathrm{ran}(m)} \mathrm{Refs}(v) \\
\mathrm{Refs}(\text{other}) &:= \varnothing
\end{aligned}$$

### 4.2 Retention Interface (Cross-Layer Contract)

Owning semantic domains (`D1.2`–`D1.6`) specify the designated value root set $\mathrm{Roots}(\Sigma) \subseteq V$ and explicit external pins $\mathrm{Pins}(\Sigma) \subseteq O$. Proof-only ghost history never contributes to $\mathrm{Roots}(\Sigma)$.

$$\mathrm{Retained}(\Sigma) \;:= \; \bigcup_{v \in \mathrm{Roots}(\Sigma)} \mathrm{Refs}(v) \;\cup\; \mathrm{Pins}(\Sigma)$$

$$\mathrm{Valid}_{\mathrm{data}}(\Sigma) \;:\iff\; \mathrm{Retained}(\Sigma) \subseteq \mathrm{dom}(\mathrm{Objects}_\Sigma)$$

### 4.3 Properties

- **Definitional:** $\mathrm{Refs}$ is total, finite, and deterministic; $\mathrm{Retained}(\Sigma)$ is derived from $\mathrm{Roots}(\Sigma)$ and $\mathrm{Pins}(\Sigma)$ without independent normative `holders` or `retainCount` state.
- **State invariant (D0 Law 7 — Referential Integrity):** $\mathrm{Valid}_{\mathrm{data}}(\Sigma)$ holds in every reachable committed state.
- **Transition obligation (D2):** Every atomic committed transaction $\Sigma \to \Sigma'$ MUST preserve $\mathrm{Retained}(\Sigma') \subseteq \mathrm{dom}(\mathrm{Objects}_{\Sigma'})$ (derived from individual admission, creation, and GC rules, including combined transactions, never via a post-hoc guard).
- **Derived theorems:** $\mathrm{Refs}(v)$ is finite and monotonic over sub-values; wire round-trip implies $\mathrm{Refs}(\mathrm{decode}(\mathrm{encode}(v))) = \mathrm{Refs}(v)$.
- **Deferred to D1.6 / Phase X:** Exact $\mathrm{Roots}(\Sigma)$ membership (ended execution archives, replayable receipts, defaults/profiles) and confirmation of opaque immutable byte objects (`S4`) belong to D1.6; any reference-counting optimization (separating GC safety $\mathrm{count}(o) = 0 \implies o \notin \mathrm{Retained}(\Sigma)$ from zero-count completeness $o \notin \mathrm{Retained}(\Sigma) \implies \mathrm{count}(o) = 0$) is a Phase X implementation refinement obligation.
