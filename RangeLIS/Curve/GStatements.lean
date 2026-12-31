import RangeLIS.Curve.GPoints

/-!
# One group: the statements (P2 for one group)

**Paper:** `lem:group-points`.

Source: P2 with (13), from H.  All programs are in `GProg.lean` and `GPoints.lean`; a statement is about these programs.  The proofs: `walkGood` (GWalk), `readsGood` (GReadsGood), `onceGood` (GOnce), `pointsGood'` and `frozenGood` (GBatch), `deskGood` (GDeskGood).

| statement | text |
|---|---|
| `WalkGood` | "The sum of `b_C`'s is at most `≲ b` by terminal incidence": every visited term once, and for each request exactly the terms with its exit |
| `ReadsGood` | H3, steps 1–3, and the paragraph on an ordinary term: the reads of H, with the allowance of one depth for all terms together |
| `OnceGood` | one batch of different requests |
| `PointsGood` | **P2**: values, least winners and contacts for `≲ 1 + b + h + k + P_G`; the ages `c` are in `B` (`View.Good.load`) |
| `FrozenGood` | "The same calculation … with full domains and zero corrections" for `≲ 1 + b + P_G` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.High (mx First Legs low high Reads)
open DynLIS.CubeOuter (Price lg)
open RangeLIS.Curve.Pass (Probe Hit)

variable {σ τ α : Type}

/-! ### The visits -/

/-- For exits that do not decrease: the list has each term with one of the exits as often as it is among all terms, with its first request; for each request the terms with its exit, with their numbers on the list. -/
def WalkGood : Prop := ∃ c : ℕ, ∀ (α : Type) (near : ℤ → Steps (List α)) (box : α → Box) (All : List α) (r κ : ℕ) (js : List ℤ),
  js.Pairwise (· ≤ ·) →
  (∀ j ∈ js, (near j).val = All.filter (fun x => exit j (box x)) ∧ (near j).cost ≤ κ ∧ (near j).val.length ≤ r) →
  let w := walkT near box 0 [] none 0 js
  (w.val.1.map Prod.fst).Subperm All ∧ (∀ x, x ∈ w.val.1.map Prod.fst ↔ x ∈ All ∧ ∃ j ∈ js, exit j (box x) = true) ∧
  (∀ x ∈ w.val.1, 0 ≤ x.2 ∧ ∀ (i : ℕ) (j : ℤ), js[i]? = some j → (exit j (box x.1) = true → x.2 ≤ i) ∧ ((i : ℤ) = x.2 → exit j (box x.1) = true)) ∧
  List.Forall₂ (fun j N => (N.map Prod.snd).Perm (All.filter fun x => exit j (box x)) ∧ ∀ q ∈ N, (w.val.1.map Prod.fst)[q.1]? = some q.2) js w.val.2 ∧
  w.val.1.length ≤ r * js.length ∧ w.cost ≤ c * (κ + r + 1) * (js.length + 1)

/-! ### The group of H for one batch -/

/-- **What H sees**: the requests of `C`, the inputs with their steep continuation below the clip, the raw scores with a steep continuation behind the exit. -/
def groupOf (Φ : Family) (G : Stand σ τ) (M : Mat) (V : View σ τ) (C : Call σ τ) : High.Group ℕ where
  d := V.d
  e := V.e
  b := C.J.size
  j i := (C.req i).j
  dl i := (C.req i).x₀
  dh i := (C.req i).x₁
  f i x := low Φ.l Φ.Λ Φ.f₁ (C.req i).i x
  fh i x := Φ.old (C.req i).i x
  T x j := if x ≤ j then M x j else M j j - (Φ.Λ + 1) * (x - j)
  box := C.box
  leg c := (C.A[c]?).elim ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩ fun Y => G.leg Y.lay.name
  cell c := (C.A[c]?).elim 0 Seen.cell
  vis := List.range C.A.size
  oth x j := x ≤ j ∧ ∃ Z ∈ G.lows, Z.box.Has x j

/-- **What is given for one group and one date**, for all lists of requests. -/
structure Base (N : Nums) (V : View σ τ) (G : Stand σ τ) (Φ : Family) (M : Mat) (n k r q miss κ B : ℕ) : Prop where
  family : Φ.Good n k
  ends : V.d = Φ.d ∧ V.e = Φ.e
  raw : Rising (pairs Φ.d Φ.e) M
  /-- a raw score loses at most one when its start goes up by one label; the continuation of `T` behind the exit needs this -/
  unit : ∀ x j, Φ.d ≤ x → x < j → j ≤ Φ.e → M x j ≤ M (x + 1) j + 1
  view : V.Good G Φ.Name Φ.old M Φ.Λ n r q miss κ B
  nums : N.Good G n k r q miss

/-- **A right list of requests.**  Only the names and the exits must be ordered (`Probe.Before` asks for more); so the full site intervals of `frozenT` are allowed. -/
structure Listed (Φ : Family) (M : Mat) (L : List Probe) : Prop where
  asked : ∀ p ∈ L, Φ.Asked M p
  order : L.Pairwise fun p p' => p.i ≤ p'.i ∧ p.j ≤ p'.j

/-- **The reads of H are right**, with one allowance `F` for all layers and other terms of a depth. -/
def ReadsGood (P : Price) (E : ℕ) : Prop := ∀ (σ τ : Type) [Inhabited σ] (N : Nums) (V : View σ τ) (G : Stand σ τ) (Φ : Family) (M : Mat) (n k r q miss κ B : ℕ) (L : List Probe),
  Base N V G Φ M n k r q miss κ B → Listed Φ M L → L.IsChain (fun p p' => (p.i, p.j) ≠ (p'.i, p'.j)) → let C := (callT N V L).val.1
    ∃ (I : ℕ → σ → (ℤ → ℤ) → Prop) (F : ℕ), C.reads.Good (groupOf Φ G M V C) I F (P.unit n κ * (r + 1) ^ E) ∧
      F ≤ (r + 1) ^ E * (κ + 1) * (L.length + (L.map Φ.weight).sum + k + 1) + (r + 1) ^ E * B

/-- **One batch.**  Every flag costs a reading and a small layer may have `κ` of them, so the price is a power of `κ`. -/
def OnceGood (P : Price) (E : ℕ) : Prop := ∀ (σ τ : Type) [Inhabited σ] (N : Nums) (V : View σ τ) (G : Stand σ τ) (Φ : Family) (M : Mat) (n k r q miss κ B : ℕ) (L : List Probe),
  Base N V G Φ M n k r q miss κ B → Listed Φ M L → L.IsChain (fun p p' => (p.i, p.j) ≠ (p'.i, p'.j)) → let A := onceT N V L
    List.Forall₂ (fun p a => Told Φ G M ((N.D + 1) * miss) p.i p.j a) L A.val ∧
      A.cost ≤ P.unit n κ * (κ + r + 1) ^ E * (L.length + (L.map Φ.weight).sum + k + B + 1)

/-- **P2, corrected points, for lists of any length** (13). -/
def PointsGood (P : Price) (E : ℕ) : Prop := ∀ (σ τ : Type) [Inhabited σ] (N : Nums) (V : View σ τ) (G : Stand σ τ) (Φ : Family) (M : Mat) (n k r q miss κ B : ℕ) (L : List Probe),
  Base N V G Φ M n k r q miss κ B → Listed Φ M L → let A := pointsT N V L
    List.Forall₂ (fun p a => Told Φ G M ((N.D + 1) * miss) p.i p.j a) L A.val ∧
      A.cost ≤ P.unit n κ * (κ + r + 1) ^ E * (L.length + (L.map Φ.weight).sum + k + B + 1)

/-- The family with its old inputs at both dates. -/
def Family.still (Φ : Family) : Family := { Φ with f₁ := Φ.f₀ }

/-- **P2 with the old inputs and zero corrections.** -/
def FrozenGood (P : Price) (E : ℕ) : Prop := ∀ (σ τ : Type) [Inhabited σ] (N : Nums) (V : View σ τ) (G : Stand σ τ) (Φ : Family) (M : Mat) (low : ℤ → Steps ℤ) (n r q miss κ B : ℕ) (L : List (ℤ × ℤ)),
  Base N V G Φ.still M n 0 r q miss κ B → (∀ i, Φ.Name i → (low i).val = Φ.l i ∧ (low i).cost ≤ κ) → OrderedPts L → (∀ x ∈ L, Φ.Name x.1 ∧ Φ.l x.1 ≤ x.2 ∧ x.2 ≤ Φ.e) →
  let A := frozenT N V low L
  List.Forall₂ (fun x a => Told Φ.still G M ((N.D + 1) * miss) x.1 x.2 a) L A.val ∧
      A.cost ≤ P.unit n κ * (κ + r + 1) ^ E * (L.length + B + 1)

end RangeLIS.Curve.One
