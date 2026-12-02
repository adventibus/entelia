module

/-!
  Entelia 0.0.2 — D1.1 Common Mathematical Domains (`Entelia.Kernel.Domains`).
  Canonical identities (`X = ℕ*`, `ρ = []`, `I = X × ℕ`, `I ≅ X \ {ρ}`),
  representable `ObjectId`, canonical `Value` with primitive `Ref(O)` only (`S9a`),
  inductive `Schema` with semantic subtyping `⊑` (`S9c`), and `Refs : V → List O`.
-/

@[expose] public section

namespace Entelia.Kernel

/-- Canonical execution identity: `X = ℕ*` with unique root `ρ = []` (D1.1 §1.1). -/
abbrev ExecId := List Nat

/-- The unique bootstrap root execution `ρ = []`. -/
def root : ExecId := []

/-- Canonical interaction identity: `I = X × ℕ` (D1.1 §1.1). -/
structure IxId where
  owner : ExecId
  n     : Nat
  deriving DecidableEq, Repr

/-- Execution identity allocated when interaction `i` creates a fresh execution: `child(x, n) = x ++ [n]`. -/
def IxId.child (i : IxId) : ExecId := i.owner ++ [i.n]

/-- Parent of a non-root execution (D1.1 §1.2). -/
def ExecId.parent : ExecId → Option ExecId
  | [] => none
  | x :: xs => some (x :: xs).dropLast

/-- Creation interaction of a non-root execution (D1.1 §1.2). -/
def ExecId.creation : ExecId → Option IxId
  | [] => none
  | x :: xs => some ⟨(x :: xs).dropLast, (x :: xs).getLast (List.cons_ne_nil x xs)⟩

/-- Canonical strict lexicographic order on `ExecId = ℕ*`. -/
def ExecId.lt : ExecId → ExecId → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a == b then ExecId.lt as bs else false

/-- Canonical strict lexicographic order on `IxId = X × ℕ` (deterministic `CancelAll`, D2 §1.5). -/
def IxId.lt (i j : IxId) : Bool :=
  if i.owner == j.owner then i.n < j.n else ExecId.lt i.owner j.owner

/-- Canonical non-strict total order on `IxId`. -/
def IxId.le (i j : IxId) : Bool := (i == j) || IxId.lt i j

private theorem dropLast_append_one {α : Type} (xs : List α) (a : α) :
    (xs ++ [a]).dropLast = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [List.cons_append, List.dropLast]
      exact congrArg (x :: ·) ih

private theorem getLast_append_one {α : Type} (xs : List α) (a : α)
    (h : xs ++ [a] ≠ []) : (xs ++ [a]).getLast h = a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      exact ih (by simp)

private theorem dropLast_append_getLast' {α : Type} (xs : List α) (h : xs ≠ []) :
    xs.dropLast ++ [xs.getLast h] = xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [List.dropLast, List.cons_append]
      exact congrArg (x :: ·) (ih (List.cons_ne_nil y ys))

/-- `child(i)` is never `root = []`. -/
theorem child_ne_root (i : IxId) : i.child ≠ root := by
  simp [IxId.child, root]

/-- Exact left inverse: `creation (child i) = some i` (D1.1 §1.2). -/
theorem creation_child (i : IxId) : i.child.creation = some i := by
  cases i with
  | mk o n =>
    cases o with
    | nil => rfl
    | cons a as =>
      change some (IxId.mk ((a :: as) ++ [n]).dropLast (((a :: as) ++ [n]).getLast _)) = some (IxId.mk (a :: as) n)
      rw [dropLast_append_one, getLast_append_one]

/-- Exact right inverse on non-root executions: `creation x = some i → child i = x` (D1.1 §1.2). -/
theorem child_creation {x : ExecId} {i : IxId} (h : x.creation = some i) : i.child = x := by
  cases x with
  | nil => simp [ExecId.creation] at h
  | cons a as =>
    simp [ExecId.creation] at h
    subst h
    exact dropLast_append_getLast' (a :: as) (List.cons_ne_nil a as)

/-- `child : I → X \ {ρ}` is injective (D1.1 §1.2). -/
theorem child_injective {i j : IxId} (h : i.child = j.child) : i = j := by
  have h1 := congrArg ExecId.creation h
  rw [creation_child, creation_child] at h1
  exact Option.some.inj h1

/-- `parent (child i) = some i.owner`. -/
theorem parent_child (i : IxId) : i.child.parent = some i.owner := by
  cases i with
  | mk o n =>
    cases o with
    | nil => rfl
    | cons a as =>
      change some ((a :: as) ++ [n]).dropLast = some (a :: as)
      rw [dropLast_append_one]

/-- Descendant relation: `y` is in `Desc(x)` iff `x` is a prefix of `y`. -/
def IsDesc (x y : ExecId) : Prop := x <+: y

/-- Prefix-incomparable executions have disjoint descendant sets (D1.1 §1.2). -/
theorem desc_disjoint {x₁ x₂ y : ExecId} (h1 : IsDesc x₁ y) (h2 : IsDesc x₂ y) :
    x₁ <+: x₂ ∨ x₂ <+: x₁ := by
  rcases h1 with ⟨t₁, rfl⟩
  rcases h2 with ⟨t₂, h2⟩
  induction x₁ generalizing x₂ with
  | nil => exact Or.inl ⟨x₂, by simp⟩
  | cons a as ih =>
    cases x₂ with
    | nil => exact Or.inr ⟨a :: as, by simp⟩
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at h2
      rcases h2 with ⟨hab, htail⟩
      subst hab
      rcases ih htail with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Or.inl ⟨r, by simp [hr]⟩
      · exact Or.inr ⟨r, by simp [hr]⟩

/-- Representable immutable object identifier (`O`, D1.1 §1.1). -/
abbrev ObjectId := Nat

/-- Canonical Value carrier `V` with primitive `Ref(O)` only (`S9a`, D1.1 §2.1). -/
inductive Value where
  | null
  | bool   (b : Bool)
  | num    (n : Int)
  | str    (s : String)
  | ref    (o : ObjectId)
  | list   (xs : List Value)
  | record (fields : List (String × Value))
  deriving Repr

mutual
  /-- Structural `ObjectId` extraction `Refs : V → List O` (D1.1 §4). -/
  def Value.refs : Value → List ObjectId
    | .null => []
    | .bool _ => []
    | .num _ => []
    | .str _ => []
    | .ref o => [o]
    | .list xs => Value.refsList xs
    | .record fs => Value.refsFields fs

  def Value.refsList : List Value → List ObjectId
    | [] => []
    | x :: xs => Value.refs x ++ Value.refsList xs

  def Value.refsFields : List (String × Value) → List ObjectId
    | [] => []
    | kv :: fs => Value.refs kv.2 ++ Value.refsFields fs
end

/-- Inductive schema carrier `𝒯` (D1.1 §3.1). `tLit` requires `v.refs = []` (`S9c`). -/
inductive Schema where
  | tAny
  | tNull
  | tBool
  | tNum
  | tStr
  | tRef
  | tList  (elem : Schema)
  | tUnion (alts : List Schema)
  | tLit   (v : Value) (hnoRef : v.refs = [])

mutual
  /-- Denotational membership `v ⊨ t` (D1.1 §3.2). -/
  def ValModels : Value → Schema → Prop
    | _, .tAny => True
    | .null, .tNull => True
    | .bool _, .tBool => True
    | .num _, .tNum => True
    | .str _, .tStr => True
    | .ref _, .tRef => True
    | .list xs, .tList s => ValModelsList xs s
    | v, .tUnion alts => ValModelsAny v alts
    | v, .tLit w _ => v = w
    | _, _ => False

  def ValModelsList : List Value → Schema → Prop
    | [], _ => True
    | x :: xs, s => ValModels x s ∧ ValModelsList xs s

  def ValModelsAny : Value → List Schema → Prop
    | _, [] => False
    | v, s :: ss => ValModels v s ∨ ValModelsAny v ss
end

/-- Semantic subtyping `s ⊑ t ⇔ ⟦s⟧ ⊆ ⟦t⟧` (D1.1 §3.2, `S9c`). -/
def SubSchema (s t : Schema) : Prop := ∀ v, ValModels v s → ValModels v t

theorem subSchema_refl (s : Schema) : SubSchema s s := fun _ hv => hv

theorem subSchema_trans {s t u : Schema} (h1 : SubSchema s t) (h2 : SubSchema t u) :
    SubSchema s u := fun v hv => h2 v (h1 v hv)

/-- Derived `Never := Union []` has empty denotation. -/
def Schema.tNever : Schema := .tUnion []

theorem not_models_never (v : Value) : ¬ ValModels v Schema.tNever := by
  cases v <;> simp [Schema.tNever, ValModels, ValModelsAny]

end Entelia.Kernel
