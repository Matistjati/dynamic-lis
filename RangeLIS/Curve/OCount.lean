import RangeLIS.Curve.OBirth

/-!
# The bill of a low crossing

**Paper:** `lem:low-step`.

Everything is a sum over both rows, and the groups of one row are disjoint: `row_caps`.
`op_price`: (32), one opening costs `≲ S save y = save p / S`.  `op_events`: a **complete** period pays for one opening, `≲ S` for each of its events, because `save ≤ 2 D` and `H = ⌈D y⌉`; `op_first`: the first opening is paid by the birth, because `D ≤ S`.
`kids_work`: (33) for all groups together.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.PaperText.Below (Ev bits)

variable {A : Maker} {Y : Spec A} {B : ℕ} {W : Truth} {I : Ind.Place} {N : Ind.Num} {C : Box} {p u now : ℕ} {Z : List PaperText.Below.Pt}

/-- **The groups of a row are disjoint.** -/
theorem Cell.row_caps (h : Cell W I N C p u now Z) (hL : 1 ≤ N.L) (hS : 2 ≤ N.S) (back : Bool) (D : ℕ) :
    ∑ k ∈ Finset.range (rowG W I N C p Z back), ((seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u back k).pop W u).card ≤ p ∧
      ∑ k ∈ Finset.range (rowG W I N C p Z back), ((seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u back k).own W u D).length ≤ ((span I C u).own W u D).length := by
  obtain ⟨d1, d2⟩ := h.division hL hS
  have bx := h.box
  cases back
  · obtain ⟨a, b⟩ := lanes_sum (W := W) (v := u) (s := D) (rowC W I N C p Z false) (rowG W I N C p Z false) d1.mono (fun a b => lane I C u a b) fun a b => ⟨rfl, rfl, rfl, rfl, rfl⟩
    have e : lane I C u (rowC W I N C p Z false 0) (rowC W I N C p Z false (rowG W I N C p Z false)) = span I C u := by rw [d1.first.1, d1.first.2]; rfl
    simp only [e] at a b
    exact ⟨(le_of_eq b).trans ((le_of_eq (card_list h.list.1 h.list.2)).trans h.held), le_of_eq a⟩
  · obtain ⟨a, b⟩ := lanes_sum (W := W) (v := u) (s := D) (rowC W I N C p Z true) (rowG W I N C p Z true) d1.mono' (fun a b => flip W I C u a b) fun a b => ⟨rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨(le_of_eq b).trans ?_, (le_of_eq a).trans (flip_own d1 bx.1.2.2 le_rfl le_rfl)⟩
    simp only [d1.first'.1, d1.first'.2]
    have m := fun c => (back_mem (W := W) (I := I) (C := C) (u := u) h.list.1 bx.1.2.2 le_rfl le_rfl c)
    rw [card_list m ((back_sorted h.list.1 h.list.2).slots.filter _)]
    exact ((List.length_filter_le _ _).trans backPts_len).trans h.held

/-! ### Numbers -/

theorem groups_le {L g g' : ℕ} (hL : 1 ≤ L) (h : g ≤ 1 + 8 * L) (h' : g' ≤ 1 + 8 * L) : 1 + g + g' ≤ 19 * L := by omega

theorem sum_div_le {m S c : ℕ} (f : ℕ → ℕ) (h : ∑ k ∈ Finset.range m, f k ≤ c) : (∑ k ∈ Finset.range m, f k / S) * S ≤ c := by
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum fun k _ => Nat.div_mul_le_self _ _).trans h

/-- All prices of one opening, times `S`. -/
theorem open_num {S L Nv s sv p V g g' q₀ q₁ c₀ c₁ K : ℕ} (hK : 1 ≤ K) (hs : 1 ≤ s) (hL : 1 ≤ L) (hg : g ≤ 1 + 8 * L) (hg' : g' ≤ 1 + 8 * L) (hLS : L * S ≤ p) (hV : V * S ≤ 5 * (Nv * p)) (hLV : L * Nv ≤ 2 * s) (hsv : sv ≤ 2 * s)
    (h0 : q₀ * S ≤ 2 * K ^ 4 * (g * S + sv * c₀)) (h1 : q₁ * S ≤ 2 * K ^ 4 * (g' * S + sv * c₁)) (c0 : c₀ ≤ 2 * p) (c1 : c₁ ≤ 2 * p) :
    (q₀ + q₁ + (1 + g + g') * (V + 1)) * S ≤ 300 * K ^ 4 * (s * p) := by
  have gg := groups_le hL hg hg'
  have k4 : 1 ≤ K ^ 4 := Nat.one_le_pow _ _ hK
  have sp : p ≤ s * p := Nat.le_mul_of_pos_left _ hs
  have a1 : (g + g') * S ≤ 19 * (s * p) := by
    calc _ ≤ 19 * L * S := Nat.mul_le_mul_right _ (by omega)
      _ = 19 * (L * S) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hLS.trans sp)
  have a2 : sv * c₀ + sv * c₁ ≤ 8 * (s * p) := by
    calc _ = sv * (c₀ + c₁) := by ring
      _ ≤ (2 * s) * (4 * p) := Nat.mul_le_mul hsv (by omega)
      _ = _ := by ring
  have a3 : (1 + g + g') * (V + 1) * S ≤ 209 * (s * p) := by
    calc _ ≤ 19 * L * (V + 1) * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ gg)
      _ = 19 * L * (V * S) + 19 * (L * S) := by ring
      _ ≤ 19 * L * (5 * (Nv * p)) + 19 * (s * p) := Nat.add_le_add (Nat.mul_le_mul_left _ hV) (Nat.mul_le_mul_left _ (hLS.trans sp))
      _ = 95 * (L * Nv) * p + 19 * (s * p) := by ring
      _ ≤ 95 * (2 * s) * p + 19 * (s * p) := Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLV)) _
      _ = _ := by ring
  calc _ = q₀ * S + q₁ * S + (1 + g + g') * (V + 1) * S := by ring
    _ ≤ 2 * K ^ 4 * (g * S + sv * c₀) + 2 * K ^ 4 * (g' * S + sv * c₁) + 209 * (s * p) := Nat.add_le_add (Nat.add_le_add h0 h1) a3
    _ = 2 * K ^ 4 * ((g + g') * S + (sv * c₀ + sv * c₁)) + 209 * (s * p) := by ring
    _ ≤ 2 * K ^ 4 * (19 * (s * p) + 8 * (s * p)) + K ^ 4 * (209 * (s * p)) := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add a1 a2)) (Nat.le_mul_of_pos_left _ k4)
    _ = 263 * K ^ 4 * (s * p) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))

/-- **What the numbers of the step and of the groups must fulfil**; `Stage.Ok.num` and `Par.Ok` supply all of it. -/
structure Fit (N M' : Ind.Num) : Prop where
  S : M'.S = N.S ∧ 2 ≤ N.S
  one : 1 ≤ N.V ∧ 1 ≤ N.L ∧ 1 ≤ N.D ∧ 1 ≤ M'.save
  wide : 4 * N.L ≤ N.S ∧ N.D ≤ N.S
  save : N.L * N.V ≤ 2 * N.save ∧ M'.save ≤ 2 * N.save ∧ N.save ≤ 2 * N.D

theorem Fit.pos {N M' : Ind.Num} (f : Fit N M') : 1 ≤ N.save := by
  have := f.save.1
  have : 1 ≤ N.L * N.V := Nat.mul_pos f.one.2.1 f.one.1
  omega

variable {M' : Ind.Num} {K κ₀ κ L H c nn : ℕ}

theorem Cell.vb_le (h : Cell W I N C p u now Z) (f : Fit N M') : vb N p W.n * N.S ≤ 5 * (N.V * p) := (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)).trans (Nat.div_mul_le_self _ _)

theorem Cell.LS (h : Cell W I N C p u now Z) (f : Fit N M') : N.L * N.S ≤ p := by
  have a := f.wide.1
  have b := h.large
  calc _ ≤ N.S * N.S := Nat.mul_le_mul_right _ (by omega)
    _ = N.S ^ 2 := by ring
    _ ≤ p := b.le

/-- **(32), one opening**: rows and profiles together, times `S`. -/
theorem Cell.rows_price (h : Cell W I N C p u now Z) (f : Fit N M') (hK : 1 ≤ K) :
    (rowQ W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u now N.S M'.save K (rowG W I N C p Z false) (rowG W I N C p Z true) + (1 + rowG W I N C p Z false + rowG W I N C p Z true) * (vb N p W.n + 1)) * N.S ≤ 300 * K ^ 4 * (N.save * p) := by
  have hS := f.S.2
  have hL := f.one.2.1
  obtain ⟨d1, d2⟩ := h.division hL hS
  have q : ((span I C u).own W u now).length ≤ p := (Nat.le_mul_of_pos_right _ (by omega)).trans h.quota
  have cs : ∀ back, ∑ k ∈ Finset.range (rowG W I N C p Z back), (seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u back k).cap W now ≤ 2 * p := fun back => by
    obtain ⟨a, b⟩ := h.row_caps hL hS back now
    have D0 : ∀ k, (seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u back k).D₀ = u := fun k => by cases back <;> rfl
    unfold Ind.Place.cap Ind.Place.loc
    simp only [D0]
    rw [Finset.sum_add_distrib]; omega
  have kq : ∀ back, (∑ k ∈ Finset.range (rowG W I N C p Z back), kidQ W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u now N.S M'.save K back k) * N.S ≤ 2 * K ^ 4 * (rowG W I N C p Z back * N.S + M'.save * ∑ k ∈ Finset.range (rowG W I N C p Z back), (seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u back k).cap W now) := fun back => by
    unfold kidQ
    refine sum_div_le _ (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.mul_sum]
  exact open_num hK f.pos hL (d2 false).1.2.2 (d2 true).1.2.2 (h.LS f) (h.vb_le f) f.save.1 f.save.2.1 (kq false) (kq true) (cs false) (cs true)

/-- The price of an opening of this crossing. -/
noncomputable def Cell.op (_ : Cell W I N C p u now Z) (M' : Ind.Num) (K nn : ℕ) : ℕ := opU W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u now N.S M'.save K (rowG W I N C p Z false) (rowG W I N C p Z true) (vb N p W.n) nn

theorem Cell.op_price (h : Cell W I N C p u now Z) (f : Fit N M') (hK : 1 ≤ K) : h.op M' K nn * N.S ≤ 300 * openU nn K * K ^ 4 * (N.save * p) := by
  unfold Cell.op opU
  calc _ = openU nn K * ((rowQ W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u now N.S M'.save K (rowG W I N C p Z false) (rowG W I N C p Z true) + (1 + rowG W I N C p Z false + rowG W I N C p Z true) * (vb N p W.n + 1)) * N.S) := by ring
    _ ≤ openU nn K * (300 * K ^ 4 * (N.save * p)) := Nat.mul_le_mul_left _ (h.rows_price f hK)
    _ = _ := by ring

/-- `H = ⌈D y⌉`. -/
theorem period_le (hS : 1 ≤ N.S) : N.D * p ≤ period N p * N.S ^ 2 := by
  unfold period
  have s : 0 < N.S ^ 2 := Nat.pow_pos hS
  have := Nat.lt_div_mul_add (a := N.D * p + N.S ^ 2 - 1) s
  omega

/-- **A complete period pays for one opening.** -/
theorem Cell.op_events (h : Cell W I N C p u now Z) (f : Fit N M') (hK : 1 ≤ K) : h.op M' K nn ≤ 600 * openU nn K * K ^ 4 * N.S * period N p := by
  have hS := f.S.2
  refine Nat.le_of_mul_le_mul_right ((h.op_price f hK).trans ?_) (show 0 < N.S by omega)
  calc _ ≤ 300 * openU nn K * K ^ 4 * (2 * N.D * p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ f.save.2.2)
    _ = 600 * openU nn K * K ^ 4 * (N.D * p) := by ring
    _ ≤ 600 * openU nn K * K ^ 4 * (period N p * N.S ^ 2) := Nat.mul_le_mul_left _ (period_le (by omega))
    _ = _ := by ring

/-- **The birth pays for the first opening.** -/
theorem Cell.op_first (h : Cell W I N C p u now Z) (f : Fit N M') (hK : 1 ≤ K) : h.op M' K nn ≤ 600 * openU nn K * K ^ 4 * p := by
  have hS := f.S.2
  refine Nat.le_of_mul_le_mul_right ((h.op_price f hK).trans ?_) (show 0 < N.S by omega)
  calc _ ≤ 300 * openU nn K * K ^ 4 * (2 * N.S * p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (f.save.2.2.trans (Nat.mul_le_mul_left _ f.wide.2)))
    _ = _ := by ring

/-- **(33) for all groups together**, until the date `D`. -/
theorem Cell.kids_work (h : Cell W I N C p u now Z) (f : Fit N M') (hK : 1 ≤ K) {V D : ℕ} {x : Cross A} {O : List Begin} {kl : Bool → List (Kid A)} {rs : Bool → ℕ → Script A}
    (E : Env Y W I C (rowG W I N C p Z false) (rowG W I N C p Z true) (rowC W I N C p Z false) (rowC W I N C p Z true) M' u now V N.S κ₀ K)
    (i : Inv Y W I C (rowG W I N C p Z false) (rowG W I N C p Z true) (rowC W I N C p Z false) (rowC W I N C p Z true) u V N.S κ₀ L H c κ D x O kl rs) (hD : D ≤ now) :
    allWk W (rowG W I N C p Z false) (rowG W I N C p Z true) rs ≤ 168 * K ^ 2 * p + 96 * K ^ 4 * N.S * (span I C u).loc W D := by
  have hS := f.S.2
  have hL := f.one.2.1
  obtain ⟨d1, d2⟩ := h.division hL hS
  have row : ∀ back, rowWk W (rs back) (rowG W I N C p Z back) ≤ 8 * K ^ 2 * (p + rowG W I N C p Z back * N.S) + 48 * K ^ 4 * N.S * (span I C u).loc W D := fun back => by
    obtain ⟨a, b⟩ := h.row_caps hL hS back D
    have ea : ar (rowG W I N C p Z false) (rowG W I N C p Z true) back = rowG W I N C p Z back := by cases back <;> rfl
    have D0 : ∀ k, (seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u back k).D₀ = u := fun k => by cases back <;> rfl
    have one : ∀ k ∈ Finset.range (rowG W I N C p Z back), wk W (rs back k) ≤ 8 * K ^ 2 * (((seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u back k).pop W u).card + N.S) + 48 * K ^ 4 * N.S * ((seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u back k).own W u D).length := fun k hk => by
      have hk := Finset.mem_range.1 hk
      rw [← ea] at hk
      obtain ⟨d, -, -, fl⟩ := i.kids back k hk
      have t := (i.claims E hD hk).total hK fl.upto
      rw [fl.place, f.S.1] at t
      unfold Ind.Place.loc at t
      rw [D0] at t
      exact t
    refine (Finset.sum_le_sum one).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right a _)) (Nat.mul_le_mul_left _ b)
  have gg := groups_le hL (d2 false).1.2.2 (d2 true).1.2.2
  have gs : (rowG W I N C p Z false + rowG W I N C p Z true) * N.S ≤ 19 * p := by
    calc _ ≤ 19 * N.L * N.S := Nat.mul_le_mul_right _ (by omega)
      _ = 19 * (N.L * N.S) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (h.LS f)
  unfold allWk
  calc _ ≤ (8 * K ^ 2 * (p + rowG W I N C p Z false * N.S) + 48 * K ^ 4 * N.S * (span I C u).loc W D) + (8 * K ^ 2 * (p + rowG W I N C p Z true * N.S) + 48 * K ^ 4 * N.S * (span I C u).loc W D) := Nat.add_le_add (row false) (row true)
    _ = 8 * K ^ 2 * (2 * p + (rowG W I N C p Z false + rowG W I N C p Z true) * N.S) + 96 * K ^ 4 * N.S * (span I C u).loc W D := by ring
    _ ≤ 8 * K ^ 2 * (2 * p + 19 * p) + 96 * K ^ 4 * N.S * (span I C u).loc W D := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left gs _)) _
    _ = _ := by ring

end RangeLIS.Curve.Low
