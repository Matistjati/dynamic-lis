import RangeLIS.PaperText.CDefs

/-! # The procedures of Part "whole array", as the text describes them

**What is modelled:** all choices and all searches of `Probe`, `External`, `Local`, the bands and `Walk`: which windows and layers are asked, the least and the
greatest pivot and row, the higher or the lower state, the columns that are tested, the short window with the least `α`, the cap. A search over columns is a
binary search that is written down (`bs`), so that its questions can be counted.

**What is not modelled:** the stored structures. A copy is the list of its point sets and the random numbers (`View`, `Hist`). A tree or a structure for scores is
represented by what the text says it returns, for the present point set and profile, computed anew from the definitions. So nothing here says that the
stored trees are right after a change: not §"Changing the copy" (seams of the trees, companion trees, the new row, the second tree), not the repairs in
`External`, not (F1) and (F2). For this see `lem:switch` (`A*.lean`), §"legs" and the appendices (`D*.lean`), and by reading. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

/-- Binary search for the first `t ∈ [lo,hi)` with `p t`; `hi` if there is none. `n` limits the number of questions. -/
def bs (p : ℕ → Prop) [DecidablePred p] : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | n+1, lo, hi => if lo < hi then
      (if p ((lo+hi)/2) then bs p n lo ((lo+hi)/2) else bs p n ((lo+hi)/2+1) hi) else hi

/-- What a tree, a layer or a probe returns: the value, the least and the greatest best row, a best pivot. -/
structure Ans (Q : ℕ) where
  val : ℤ
  lo : ℕ
  hi : ℕ
  piv : Option (Piv Q)

/-- The data that a probe reads: the parameters, the points at the build, the random numbers, the present points, the keys, the profile. -/
structure View (Q : ℕ) where
  S : ℕ
  M : ℕ
  Y : ℕ
  P0 : Finset (ℕ × ℕ)
  χ : Fin Q → ℕ
  P : Finset (ℕ × ℕ)
  K : Finset ℕ
  f : ℕ → ℕ

variable {Q : ℕ}

/-- The answers that `Probe(z)` compares: the row `z`; the short windows; the layers of the windows of the other scales.
A layer returns the least best row for its least best pivot, and the greatest best row for its greatest best pivot. -/
inductive Answer (C : View Q) (z : ℕ) : Ans Q → Prop
  | row : Answer C z ⟨C.f z, z, z, none⟩
  | short (W : ℕ × ℕ) (lo hi : ℕ) (hW : W ∈ windows C.M C.Y C.P0 C.S) (h1 : W.1 ≤ z) (h2 : z ≤ W.2)
      (hlo : IsLeast {x | BestIn ((winRows C.K W).filter (· ≤ z)) (fun x => (C.f x : ℤ) + T C.M C.P x z) x} lo)
      (hhi : IsGreatest {x | BestIn ((winRows C.K W).filter (· ≤ z)) (fun x => (C.f x : ℤ) + T C.M C.P x z) x} hi) :
      Answer C z ⟨(C.f lo : ℤ) + T C.M C.P lo z, lo, hi, none⟩
  | layer (D : ℕ) (W : ℕ × ℕ) (q : Fin Q) (p p' pb : ℕ × ℕ) (lo hi : ℕ) (hD : IsScale C.S C.M D) (hD2 : 2 * C.S ≤ D)
      (hW : W ∈ windows C.M C.Y C.P0 D) (h1 : W.1 ≤ z) (h2 : z ≤ W.2)
      (hp : BestIn ((layer C.P0 W D (C.χ q)).filter (·.2 ≤ z)) (sndVal C.M C.P C.K C.f W z) p)
      (hpl : ∀ r, BestIn ((layer C.P0 W D (C.χ q)).filter (·.2 ≤ z)) (sndVal C.M C.P C.K C.f W z) r → p.2 ≤ r.2)
      (hp' : BestIn ((layer C.P0 W D (C.χ q)).filter (·.2 ≤ z)) (sndVal C.M C.P C.K C.f W z) p')
      (hpg : ∀ r, BestIn ((layer C.P0 W D (C.χ q)).filter (·.2 ≤ z)) (sndVal C.M C.P C.K C.f W z) r → r.2 ≤ p'.2)
      (hpb : BestIn ((layer C.P0 W D (C.χ q)).filter (·.2 ≤ z)) (sndVal C.M C.P C.K C.f W z) pb)
      (hlo : IsLeast {x | BestIn (legRows C.K W p) (fstVal C.P C.f p) x} lo)
      (hhi : IsGreatest {x | BestIn (legRows C.K W p') (fstVal C.P C.f p') x} hi) :
      Answer C z ⟨sndVal C.M C.P C.K C.f W z p, lo, hi, some (D, W, q, pb)⟩

/-- `Probe(z)` returns `r`: the largest value, the least and the greatest row that belong to it, and a best pivot, one whose
layer reaches the largest value, if there is any. -/
structure IsProbe (C : View Q) (z : ℕ) (r : Ans Q) : Prop where
  val : ∃ a, Answer C z a ∧ a.val = r.val
  max : ∀ a, Answer C z a → a.val ≤ r.val
  lo : ∃ a, Answer C z a ∧ a.val = r.val ∧ a.lo = r.lo
  lo_le : ∀ a, Answer C z a → a.val = r.val → r.lo ≤ a.lo
  hi : ∃ a, Answer C z a ∧ a.val = r.val ∧ a.hi = r.hi
  le_hi : ∀ a, Answer C z a → a.val = r.val → a.hi ≤ r.hi
  piv : ∀ v, r.piv = some v → ∃ a, Answer C z a ∧ a.val = r.val ∧ a.piv = some v
  nopiv : r.piv = none → ∀ a, Answer C z a → a.val = r.val → a.piv = none

open Classical in
/-- A probe, as a function: some result that the description allows. -/
noncomputable def probe (C : View Q) (z : ℕ) : Ans Q :=
  if h : ∃ r, IsProbe C z r then h.choose else ⟨0, 0, 0, none⟩

/-- An interval that an operation returns; `none` is the empty one. -/
def InI (I : Option (ℕ × ℕ)) (z : ℕ) : Prop := ∃ a b, I = some (a, b) ∧ a ≤ z ∧ z ≤ b

/-- The number of questions of a binary search over the columns `0, …, Y`. -/
def lgY (Y : ℕ) : ℕ := Nat.log 2 (Y + 1) + 1

open Classical in
/-- `External([x₁,x₂],±)`, the returned interval: `{z : λ↑(z) ≥ x₁} ∩ {z : ρ↑(z) ≤ x₂}`, by two binary searches with probes in the
higher state `C`. -/
noncomputable def external (C : View Q) (x1 x2 : ℕ) : Option (ℕ × ℕ) :=
  let a := bs (fun z => x1 ≤ (probe C z).lo) (lgY C.Y) 0 (C.Y + 1)
  let b := bs (fun z => x2 < (probe C z).hi) (lgY C.Y) 0 (C.Y + 1)
  if a < b then some (a, b - 1) else none

/-! ## Local events. `U` is the view in the higher state, `L` in the lower one, `c` the point. -/

/-- `{x ∈ [α, k*) : T↑(x,z) > T↓(x,z)}`. -/
def gain (M : ℕ) (Pu Pl : Finset (ℕ × ℕ)) (α k z : ℕ) : Finset ℕ :=
  (Finset.Ico α k).filter fun x => T M Pl x z < T M Pu x z

/-- A band `[s₀,s₁]` of the short window `W`: a maximal interval of columns of `[k*,β]` on which the set of the starts that gain is not
empty and stays the same. -/
structure IsBand (M : ℕ) (Pu Pl : Finset (ℕ × ℕ)) (W : ℕ × ℕ) (k s0 s1 : ℕ) : Prop where
  le : s0 ≤ s1
  lo : k ≤ s0
  hi : s1 ≤ W.2
  ne : (gain M Pu Pl W.1 k s0).Nonempty
  same : ∀ s, s0 ≤ s → s ≤ s1 → gain M Pu Pl W.1 k s = gain M Pu Pl W.1 k s0
  left : s0 = k ∨ gain M Pu Pl W.1 k (s0-1) ≠ gain M Pu Pl W.1 k s0
  right : s1 = W.2 ∨ gain M Pu Pl W.1 k (s1+1) ≠ gain M Pu Pl W.1 k s0

/-- The column that is tested in the band `[s₀,s₁]`: "the first column `z` with `λ↑(z) ≥ r₀`, if there is one". -/
def IsBandTest (U L : View Q) (k s : ℕ) : Prop :=
  ∃ W ∈ windows U.M U.Y U.P0 U.S, W.1 < k ∧ k ≤ W.2 ∧ ∃ s0 s1, IsBand U.M U.P L.P W k s0 s1 ∧
    IsLeast {z | s0 ≤ z ∧ z ≤ s1 ∧ sInf (gain U.M U.P L.P W.1 k s0 : Set ℕ) ≤ (probe U z).lo} s

open Classical in
/-- `q'`: the last `y ∈ [q,β]` with `w + b↓(y) = f̂↓(y)`, by binary search (the value `f̂↓(y)` comes from a probe). -/
noncomputable def walkEnd (L : View Q) (v : Piv Q) (q : ℕ) : ℕ :=
  bs (fun y => ¬ sndVal L.M L.P L.K L.f v.2.1 y v.2.2.2 = (probe L y).val) (lgY L.Y) (q+1) (v.2.1.2 + 1) - 1

open Classical in
/-- `i`: the first column in `[q,q'] ∩ H_p`, if there is one; `H_p` is the set of the columns with `b↑ > b↓`. -/
noncomputable def walkI (U L : View Q) (v : Piv Q) (q q' : ℕ) : Finset ℕ :=
  ((Finset.Icc q q').filter fun y => ch L.P v.2.2.2 (L.M, y) < ch U.P v.2.2.2 (L.M, y) ∧
    ∀ y' ∈ Finset.Icc q q', ch L.P v.2.2.2 (L.M, y') < ch U.P v.2.2.2 (L.M, y') → y ≤ y')

open Classical in
/-- The right end `β` of "the short window `(α,β]` with `q ≤ β` and the least `α`". -/
noncomputable def walkShort (L : View Q) (q : ℕ) : ℕ :=
  if h : ((windows L.M L.Y L.P0 L.S).filter fun W => q ≤ W.2).Nonempty then
    (Finset.exists_min_image _ (fun W : ℕ × ℕ => W.1) h).choose.2 else q

/-- One round of the walk at `q`: `none` if it stops, otherwise the columns to test and the next `q`. -/
noncomputable def walkRound (U L : View Q) (k q : ℕ) : Option (Finset ℕ × ℕ) :=
  if k ≤ (probe L q).lo then none
  else match (probe L q).piv with
    | some v => some ({q, walkEnd L v q} ∪ walkI U L v q (walkEnd L v q), walkEnd L v q + 1)
    | none => some (∅, walkShort L q + 1)

/-- The walk from `q` with at most `n` rounds: the columns to test. -/
noncomputable def walk (U L : View Q) (k : ℕ) : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | n+1, q => if L.Y < q then ∅ else match walkRound U L k q with
    | none => ∅
    | some (t, q') => t ∪ walk U L k n q'

/-- The number of the rounds of the walk from `q`, if at most `n` are allowed. -/
noncomputable def walkLen (U L : View Q) (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, q => if L.Y < q then 0 else match walkRound U L k q with
    | none => 1
    | some (_, q') => 1 + walkLen U L k n q'

open Classical in
/-- The scales `S 2^i ≤ M`. -/
noncomputable def scales (S M : ℕ) : Finset ℕ := (Finset.range (M+1)).filter (IsScale S M)

open Classical in
/-- All pivots of the copy, each with its place. -/
noncomputable def allPiv (S M Y : ℕ) (P0 : Finset (ℕ × ℕ)) (χ : Fin Q → ℕ) : Finset (Piv Q) :=
  ((scales S M).filter (2 * S ≤ ·)).biUnion fun D => (windows M Y P0 D).biUnion fun W =>
    Finset.univ.biUnion fun q => (layer P0 W D (χ q)).image fun p => (D, W, q, p)

/-- The cap for the number of rounds: `r + g + 1`, with `r` pivots and `g` short windows in the copy. -/
noncomputable def cap (L : View Q) : ℕ := #(allPiv L.S L.M L.Y L.P0 L.χ) + #(windows L.M L.Y L.P0 L.S) + 1

open Classical in
/-- `Local`, the returned interval: test the columns of the bands and of the walk by a probe in each state; from a column that has
changed, find both ends by binary search. -/
noncomputable def localI (U L : View Q) (k : ℕ) : Option (ℕ × ℕ) :=
  if h : ∃ z, (IsBandTest U L k z ∨ z ∈ walk U L k (cap L) k) ∧ (probe L z).val < (probe U z).val then
    some (bs (fun z => (probe L z).val < (probe U z).val) (lgY L.Y) 0 h.choose,
      bs (fun z => ¬ (probe L z).val < (probe U z).val) (lgY L.Y) (h.choose + 1) (L.Y + 1) - 1)
  else none

end RangeLIS.PaperText.Cube
