import RangeLIS.Curve.QHCallMild

/-!
# The units of the calls: the units of the searches are at most those of the composition

**Paper:** `lem:row-screen`, `cor:row-long`.

`firstP`, `moveQ` count the work of the searches with the tale of a term, `startP`, `moveP` (for `CallCosts`) with the programs of the state.
`firstP_le`: at most twice, since a high cell has a layer.  `need_le`: a new selector of a flat term.  `moveQ_le`: the work after an event.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open DynLIS.CubeOuter (Price)
open RangeLIS.Curve.Ind (Desk₀ TermKit Depth startP moveP needP topOf refOf Fam)

variable {B : Lab} {P : Price} {g : Gen} {x : Desk₀} {C : Term} {D : ℕ}

/-- The names that a search visits at its birth. -/
theorem count_eq (φ : Fam) : φ.count = if φ.real then (φ.n₁ + 1 - φ.n₀).toNat else 0 := rfl

theorem need_le (hB : B.Ok g P) (hD : B.Desk g x D) (hC : C ∈ g.terms) (hh : B.hi C = false) (hR : (B.flat C).R = B.I.score B.W) {t : ℕ} (h1 : B.u ≤ t) (h2 : t ≤ D) :
    flatNeed ((B.flat C).slab B.φ 0) ((B.flat C).Z t) ((B.flat C).R t) + 1 = needP B.W B.I x.kit C t := by
  obtain ⟨-, e, u⟩ := hB.flat C hC hh
  have T := hD.flat C hC hh
  unfold flatNeed needP
  show (if (B.flat C).z.r₂ ≤ (B.flat C).z.c₁ then ((B.flat C).R t (B.flat C).z.r₁ (B.flat C).z.c₂).toNat else ((B.flat C).Z t).length) + 1 = _
  rw [e, hR]
  split_ifs with c
  · rfl
  · rw [(T.pts (by rw [e]; exact c) t (by rw [u]; exact h1) h2).1]

theorem last_birth (hB : B.Ok g P) (hD : B.Desk g x D) (hC : C ∈ g.terms) (hh : B.hi C = false) (hu : B.u ≤ D) : (x.kit.last C B.u).val = B.u := by
  obtain ⟨o, -, u⟩ := hB.flat C hC hh
  have T := hD.flat C hC hh
  have l := (o.last B.u u.le hB.span.1).1
  rw [(T.last B.u u.le hu).1]
  omega

/-- **The searches of a term at a birth**, in the units of `startP`. -/
theorem firstP_le (hB : B.Ok g P) (hD : B.Desk g x B.u) (hC : C ∈ g.terms) (hR : (B.flat C).R = B.I.score B.W) (some : B.hi C = true → x.kit.stand C ≠ []) {real : Bool} :
    B.firstP x real B.u C ≤ 2 * startP B.W B.I x.kit (if real then (B.φ.n₁ + 1 - B.φ.n₀).toNat else 0) B.u C := by
  unfold Lab.firstP startP
  cases hh : B.hi C
  · have hk : x.kit.high C = false := (hD.flat C hC hh).high
    rw [hk]
    simp only [Bool.false_eq_true, if_false]
    rw [last_birth hB hD hC hh le_rfl, ← need_le hB hD hC hh hR le_rfl le_rfl]
    omega
  · obtain ⟨-, -, -, u, -⟩ := hB.high C hC hh
    have T := hD.high C hC hh
    have hk : x.kit.high C = true := T.high
    rw [hk]
    simp only [if_true]
    rw [(T.pts B.u u.le le_rfl).1]
    obtain ⟨l, L, e⟩ := List.exists_cons_of_ne_nil (some hh)
    rw [e, List.map_cons, List.sum_cons]
    omega

/-- The price of an adoption of one layer, as `moveP` has it. -/
noncomputable def turnP (W : Ind.Truth) (I : Ind.Place) (Y : Depth) (q v : ℕ) (C : Term) (l : StandLayer) : ℕ := (1 + q + (l.p₁ + 1 - l.p₀).toNat) * ∑ u ∈ Finset.Ico (refOf (Y.at_ C l) v) (v + 1), I.seen W C.dom u

/-- **The searches of a term after an event**, in the units of `moveP`. -/
theorem moveQ_le (hB : B.Ok g P) {v : ℕ} (hD : B.Desk g x (v + 1)) (hE : B.u ≤ v + 1 ∧ v + 1 ≤ B.E) (hC : C ∈ g.terms) (hR : (B.flat C).R = B.I.score B.W) (he : B.ev C = B.I.seen B.W C.dom) (hl : (B.flat C).last = fun t => (x.kit.last C t).val) {Y : Depth} {q : ℕ} :
    B.moveQ x (turnP B.W B.I Y q v) (v + 1) C ≤ moveP B.W B.I Y x.kit q B.u v C := by
  unfold Lab.moveQ moveP
  cases hh : B.hi C
  · obtain ⟨o, -, u⟩ := hB.flat C hC hh
    have hk : x.kit.high C = false := (hD.flat C hC hh).high
    rw [hk]
    simp only [Bool.false_eq_true, if_false]
    have l := (o.last (v + 1) (by omega) hE.2).1
    rw [u] at l
    rw [need_le hB hD hC hh hR l.1 l.2, he, hl, Nat.add_sub_cancel]
  · have hk : x.kit.high C = true := (hD.high C hC hh).high
    rw [hk]
    simp only [if_true]
    exact le_rfl

end RangeLIS.Curve.Quest
