import RangeLIS.Curve.OPart

/-!
# The state of a low cell at the date `D`, and the price of one period

**Paper:** `lem:low-step`.

`Stand`: everything that is known of the state `x`: the cell, the numbers, the groups with their claims, the openings.
`Stand.rows`: all rows and loads of one period are `≲ P_C = lo p / S²`: the rows by `(1 + L) D ≤ 4 lo`, the loads by `max hi lo ≤ 4 lo` of the group and the disjoint slices.
`Stand.part`: (21) between two dates of one period, in the shape of `FlatTerm`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.PaperText.Below (bits)

/-- `low` of `Num.Ok` and of the numbers of the groups. -/
structure FitLo (N M' : Ind.Num) : Prop where
  rows : (1 + N.L) * N.D ≤ 4 * N.lo
  loads : max M'.hi M'.lo ≤ 4 * N.lo

/-- `P_C` of the low cell. -/
def pc (N : Ind.Num) (p : ℕ) : ℕ := N.lo * p / N.S ^ 2

structure Stand {A : Maker} (Y : Spec A) (W : Truth) (I : Ind.Place) (N : Ind.Num) (C : Box) (p u now : ℕ) (Z : List PaperText.Below.Pt) (M' : Ind.Num) (κ₀ K κ nn : ℕ) (D : ℕ) (x : Cross A) (O : List Begin) (kl : Bool → List (Kid A)) (rs : Bool → ℕ → Script A) : Prop where
  cell : Cell W I N C p u now Z
  fit : Fit N M'
  lo : FitLo N M'
  env : Env Y W I C (rowG W I N C p Z false) (rowG W I N C p Z true) (rowC W I N C p Z false) (rowC W I N C p Z true) M' u now (vb N p W.n) N.S κ₀ K
  live : Live Y W I C (rowG W I N C p Z false) (rowG W I N C p Z true) (rowC W I N C p Z false) (rowC W I N C p Z true) u (vb N p W.n) N.S κ₀ (bits W.n) (period N p) (p + 1) κ (periodGood.1.unit nn 0) D x O kl rs
  hK : 1 ≤ K
  upto : D ≤ now
  big : W.n ^ 4 ≤ nn ∧ 64 * (W.n + 2) ≤ nn ∧ p + 1 ≤ nn ∧ rowG W I N C p Z false ≤ nn ∧ rowG W I N C p Z true ≤ nn
  kap : openGood.1.unit nn 0 ≤ κ
  /-- the records of a generation are records of its group -/
  size : p ≤ W.n + W.es.length

variable {A : Maker} {Y : Spec A} {W : Truth} {I : Ind.Place} {N : Ind.Num} {C : Box} {p u now : ℕ} {Z : List PaperText.Below.Pt} {M' : Ind.Num} {κ₀ K κ nn : ℕ} {D : ℕ} {x : Cross A} {O : List Begin} {kl : Bool → List (Kid A)} {rs : Bool → ℕ → Script A}

theorem Stand.lo_pos (h : Stand Y W I N C p u now Z M' κ₀ K κ nn D x O kl rs) : 1 ≤ N.lo := by
  have a := h.lo.rows
  have : 1 ≤ (1 + N.L) * N.D := Nat.mul_pos (by omega) h.fit.one.2.2.1
  omega

theorem Stand.pc_pos (h : Stand Y W I N C p u now Z M' κ₀ K κ nn D x O kl rs) : 1 ≤ pc N p := by
  have s := h.fit.S.2
  rw [pc, Nat.one_le_div_iff (Nat.pow_pos (by omega))]
  exact h.cell.large.le.trans (Nat.le_mul_of_pos_left _ h.lo_pos)

/-- `D y ≤ H ≤ 2 D y`. -/
theorem Stand.period_up (h : Stand Y W I N C p u now Z M' κ₀ K κ nn D x O kl rs) : 1 ≤ period N p ∧ period N p * N.S ^ 2 ≤ 2 * (N.D * p) := by
  have s := h.fit.S.2
  have s2 : 0 < N.S ^ 2 := Nat.pow_pos (by omega)
  have dp : p ≤ N.D * p := Nat.le_mul_of_pos_left _ h.fit.one.2.2.1
  have l := h.cell.large
  constructor
  · have := period_le (N := N) (p := p) (by omega)
    by_contra q
    have z : period N p = 0 := by omega
    rw [z, Nat.zero_mul] at this; omega
  · have : period N p * N.S ^ 2 ≤ N.D * p + N.S ^ 2 - 1 := Nat.div_mul_le_self _ _
    omega

theorem mul_div_two {a P s : ℕ} (hs : 0 < s) (hp : s ≤ P) {r : ℕ} (h : r * s ≤ a * P) : r ≤ 2 * a * (P / s) := by
  have q : P < (P / s + 1) * s := by have := Nat.lt_div_mul_add (a := P) hs; rw [Nat.add_mul, Nat.one_mul]; exact this
  have o : 1 ≤ P / s := (Nat.one_le_div_iff hs).2 hp
  refine Nat.le_of_mul_le_mul_right (h.trans ?_) hs
  calc a * P ≤ a * ((P / s + 1) * s) := Nat.mul_le_mul_left _ q.le
    _ ≤ a * ((2 * (P / s)) * s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

/-- **All rows and loads of one period are `≲ P_C`.** -/
theorem Stand.rows (h : Stand Y W I N C p u now Z M' κ₀ K κ nn D x O kl rs) {m : ℕ} (hm : m ≤ 3 * period N p) :
    rowsP W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u now M' K (rowG W I N C p Z false) (rowG W I N C p Z true) m ≤ 1300 * K ^ 3 * pc N p := by
  have hS := h.fit.S.2
  have hL := h.fit.one.2.1
  have s2 : 0 < N.S ^ 2 := Nat.pow_pos (by omega)
  have k3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ h.hK
  obtain ⟨p1, p2⟩ := h.period_up
  obtain ⟨d1, d2⟩ := h.cell.division hL hS
  have gg := groups_le hL (d2 false).1.2.2 (d2 true).1.2.2
  have a1 : (1 + rowG W I N C p Z false + rowG W I N C p Z true) * (m + 1) * N.S ^ 2 ≤ 608 * (N.lo * p) := by
    calc _ ≤ 19 * N.L * (4 * period N p) * N.S ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul gg (by omega))
      _ = 76 * N.L * (period N p * N.S ^ 2) := by ring
      _ ≤ 76 * N.L * (2 * (N.D * p)) := Nat.mul_le_mul_left _ p2
      _ = 152 * (N.L * N.D) * p := by ring
      _ ≤ 152 * (4 * N.lo) * p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by omega)).trans h.lo.rows))
      _ = _ := by ring
  have q : ((span I C u).own W u now).length ≤ p := (Nat.le_mul_of_pos_right _ (by omega)).trans h.cell.quota
  have a2 : ∀ back, (∑ k ∈ Finset.range (rowG W I N C p Z back), ld W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u now M' K back k) * N.S ^ 2 ≤ 8 * K ^ 3 * (N.lo * p) := fun back => by
    obtain ⟨a, b⟩ := h.cell.row_caps hL hS back now
    have D0 : ∀ k, (seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u back k).D₀ = u := fun k => by cases back <;> rfl
    have cs : ∑ k ∈ Finset.range (rowG W I N C p Z back), (seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u back k).cap W now ≤ 2 * p := by
      unfold Ind.Place.cap Ind.Place.loc
      simp only [D0]
      rw [Finset.sum_add_distrib]; omega
    have e : (∑ k ∈ Finset.range (rowG W I N C p Z back), ld W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u now M' K back k) * N.S ^ 2 ≤ ∑ k ∈ Finset.range (rowG W I N C p Z back), K ^ 3 * max M'.hi M'.lo * (seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u back k).cap W now := by
      unfold ld; rw [h.fit.S.1]; exact sum_div_le _ le_rfl
    refine e.trans ?_
    rw [← Finset.mul_sum]
    calc _ ≤ K ^ 3 * (4 * N.lo) * (2 * p) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h.lo.loads) cs
      _ = _ := by ring
  have lp : N.S ^ 2 ≤ N.lo * p := h.cell.large.le.trans (Nat.le_mul_of_pos_left _ h.lo_pos)
  have := mul_div_two (a := 650 * K ^ 3) s2 lp (r := rowsP W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u now M' K (rowG W I N C p Z false) (rowG W I N C p Z true) m) (by
    unfold rowsP
    rw [Nat.add_mul, Nat.add_mul]
    refine (Nat.add_le_add (Nat.add_le_add a1 (a2 false)) (a2 true)).trans ?_
    calc _ ≤ 608 * K ^ 3 * (N.lo * p) + 8 * K ^ 3 * (N.lo * p) + 8 * K ^ 3 * (N.lo * p) := by
          refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ k3)) _) _
      _ = 624 * K ^ 3 * (N.lo * p) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
  refine this.trans (le_of_eq ?_)
  unfold pc; ring

/-- The events of one period. -/
theorem Stand.within (h : Stand Y W I N C p u now Z M' κ₀ K κ nn D x O kl rs) {j t : ℕ} (hj : j < O.length) (h1 : O[j].date ≤ t) (h2 : t ≤ stop O D j) (h3 : t ≤ D) : ((span I C u).own W O[j].date t).length ≤ period N p := by
  rcases Nat.lt_or_ge (j + 1) O.length with l | l
  · have e : stop O D j = O[j + 1].date := by unfold stop; rw [List.getElem?_map, List.getElem?_eq_getElem l]; rfl
    rw [e] at h2
    have := (h.live.gaps j l).1
    rw [Ind.Place.own_split h1 h2, List.length_append] at this
    omega
  · have e : O.getLast? = some O[j] := by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; congr 2; omega
    have := h.live.run _ e
    have s := h.live.short
    rw [Ind.Place.own_split h1 h3, List.length_append] at this
    omega

theorem Stand.short3 (h : Stand Y W I N C p u now Z M' κ₀ K κ nn D x O kl rs) {s t : ℕ} (h0 : u ≤ s) (h1 : s ≤ t) (h2 : t ≤ D) : 3 * ((span I C u).own W s t).length ≤ W.n ^ 2 + W.es.length ∧ 3 * ((span I C u).own W s t).length ≤ nn := by
  have a := h.cell.quota
  have w := h.fit.wide.1
  have l := h.fit.one.2.1
  have la := h.env.labels
  have od := h.env.order
  have q : ((span I C u).own W s t).length ≤ (span I C u).loc W now := by
    show _ ≤ ((span I C u).own W u now).length
    rw [Ind.Place.own_split (h0.trans h1) (h2.trans h.upto), Ind.Place.own_split h0 h1, List.length_append, List.length_append]; omega
  have b : 3 * ((span I C u).own W s t).length ≤ p := by
    calc _ ≤ N.S * (span I C u).loc W now := Nat.mul_le_mul (by omega) q
      _ = (span I C u).loc W now * N.S := Nat.mul_comm _ _
      _ ≤ p := a
  have n1 : W.n ≤ W.n ^ 2 := Nat.le_self_pow (by norm_num) _
  have := h.size; have := h.big.2.2.1
  exact ⟨by omega, by omega⟩

/-- The constant of `Stand.part`. -/
noncomputable def partV (nn K κ : ℕ) : ℕ := partU nn K κ * (1300 * K ^ 3)

/-- **(21) between two dates of one period, at the price `P_C`.** -/
theorem Stand.part (h : Stand Y W I N C p u now Z M' κ₀ K κ nn D x O kl rs) {j s t : ℕ} (hj : j < O.length) (h1 : O[j].date ≤ s) (h2 : s ≤ t) (h3 : t ≤ stop O D j) (h4 : t ≤ D) :
    let r := x.partT j s t; ∃ ρ, r.val.Good (full C.r₁ C.c₁ C.c₁ C.c₂) (fun i k => I.score W t i k - I.score W s i k) (lowScreenGood.1.unit nn 0) (19 * ((K + 6 + κ) * (K + 1)) * ((span I C u).own W s t).length) ρ ∧ ρ + r.cost ≤ partV nn K κ * pc N p := by
  intro r
  have uj := (h.live.inv.past _ (List.getElem_mem hj)).1
  obtain ⟨m2, m3⟩ := h.short3 uj (h1.trans h2) h4
  obtain ⟨ρ, a, b⟩ := part_spec h.live.inv h.env ⟨h.fit.one.2.2.2, by rw [h.fit.S.1]; have := h.fit.S.2; omega⟩ rfl h.upto ⟨h.big.2.1, h.big.2.2.2⟩ h.big.2.2.1 hj h1 h2 h3 h4 le_rfl m2 m3
  refine ⟨ρ, a, b.trans ?_⟩
  refine (Nat.mul_le_mul_left _ (h.rows (Nat.mul_le_mul_left _ (h.within hj (h1.trans h2) h3 h4)))).trans (le_of_eq ?_)
  unfold partV; ring

end RangeLIS.Curve.Low
