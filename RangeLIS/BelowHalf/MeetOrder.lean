module

public import RangeLIS.BelowHalf.MeetDefs

/-!
# One live weighted maximum: winners, rows, and the shape of `f_z`

* `wins_swap`, `least_up`, `greatest_up`: with increasing differences, winners in inverted order can be exchanged; so the least and the
  greatest winner do not decrease.
* `valley`, `falls`, `rises`: `f_z = G - M z ·` first falls and then rises, weakly. `sits_convex`: its minimizers form an interval.
* `sits_swap`, `start_up`, `last_up`: the minimizers of two rows can be exchanged in the same way; so both ends of `I_z` do not decrease.
  This holds for every function `G` of the argument.
* `wins_iff`: the winners at `x` are exactly the rows with `x ∈ I_z` in which the minimum of `f_z` is the weight.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Meet

variable {S : Shape} {M : Mat} {b G : ℤ → ℤ}

/-! ### Feasible pairs -/

theorem Shape.Feas.right {z x y : ℤ} (h : S.Feas z x) (hy : x ≤ y) (hy' : y < S.stop) : S.Feas z y :=
  ⟨h.1, h.2.1.trans hy, hy'⟩

theorem Shape.Feas.between {z x y w : ℤ} (h : S.Feas z x) (h' : S.Feas z w) (hx : x ≤ y) (hw : y ≤ w) : S.Feas z y :=
  h.right hx (hw.trans_lt h'.2.2)

theorem Shape.Good.up {z g x : ℤ} (hS : S.Good) (h : S.Feas z x) (hg : S.Row g) (hz : g ≤ z) : S.Feas g x :=
  ⟨hg, (hS.mono g z hg h.1 hz).trans h.2.1, h.2.2⟩

theorem Shape.Good.first (hS : S.Good) {z x : ℤ} (h : S.Feas z x) : S.Col x := by
  have hl : S.Row S.lo := ⟨le_rfl, h.1.1.trans_lt h.1.2⟩
  exact ⟨(hS.mono _ _ hl h.1 h.1.1).trans h.2.1, h.2.2⟩

/-- A smaller range of rows is again a good shape. -/
theorem Shape.Good.cut (hS : S.Good) {s t : ℤ} (h : S.lo ≤ s) (h' : t ≤ S.hi) : (S.cut s t).Good where
  mono a c ha hc := hS.mono a c ⟨h.trans ha.1, ha.2.trans_le h'⟩ ⟨h.trans hc.1, hc.2.trans_le h'⟩
  full z hz := hS.full z ⟨h.trans hz.1, hz.2.trans_le h'⟩

theorem Shape.feas_cut {s t z x : ℤ} (h : S.lo ≤ s) (h' : t ≤ S.hi) : (S.cut s t).Feas z x ↔ S.Feas z x ∧ s ≤ z ∧ z < t := by
  constructor
  · rintro ⟨⟨a, c⟩, d, e⟩; exact ⟨⟨⟨h.trans a, lt_of_lt_of_le c h'⟩, d, e⟩, a, c⟩
  · rintro ⟨⟨_, d, e⟩, a, c⟩; exact ⟨⟨a, c⟩, d, e⟩

theorem Rising.cut (hM : Rising S M) {s t : ℤ} (h : S.lo ≤ s) (h' : t ≤ S.hi) : Rising (S.cut s t) M := by
  intro a c j k ha hac hc hjk hk
  exact hM a c j k ⟨h.trans ha.1, lt_of_lt_of_le ha.2 h'⟩ hac ((Shape.feas_cut h h').1 hc).1 hjk hk

/-! ### Winners -/

/-- **Exchange of winners**: `z` wins at `x`, an earlier row `w` wins at a later `y`. Then `w` wins at `x` and `z` wins at `y`. -/
theorem wins_swap (hS : S.Good) (hM : Rising S M) (hG : Top S b M G) {z w x y : ℤ} (h : Wins S b M G z x) (h' : Wins S b M G w y)
    (hw : w ≤ z) (hx : x ≤ y) : Wins S b M G w x ∧ Wins S b M G z y := by
  have f1 : S.Feas w x := hS.up h.1 h'.1.1 hw
  have f2 : S.Feas z y := h.1.right hx h'.1.2.2
  have := hM w z x y h'.1.1 hw h.1 hx h'.1.2.2
  have a := hG.le _ _ f1
  have c := hG.le _ _ f2
  have := h.2
  have := h'.2
  exact ⟨⟨f1, by linarith⟩, f2, by linarith⟩

theorem least_up (hS : S.Good) (hM : Rising S M) (hG : Top S b M G) {x y l l' : ℤ} (hx : x ≤ y)
    (h : IsLeast {z | Wins S b M G z x} l) (h' : IsLeast {z | Wins S b M G z y} l') : l ≤ l' := by
  by_contra hc
  exact hc (h.2 (wins_swap hS hM hG h.1 h'.1 (not_le.1 hc).le hx).1)

theorem greatest_up (hS : S.Good) (hM : Rising S M) (hG : Top S b M G) {x y l l' : ℤ} (hx : x ≤ y)
    (h : IsGreatest {z | Wins S b M G z x} l) (h' : IsGreatest {z | Wins S b M G z y} l') : l ≤ l' := by
  by_contra hc
  exact hc (h'.2 (wins_swap hS hM hG h.1 h'.1 (not_le.1 hc).le hx).2)

/-! ### Rows -/

/-- **`f_z` has no inner hill.** -/
theorem valley (hS : S.Good) (hM : Rising S M) (hG : Top S b M G) {z x y w : ℤ} (hx : S.Feas z x) (hw : S.Feas z w) (h : x ≤ y)
    (h' : y ≤ w) : G y - M z y ≤ G x - M z x ∨ G y - M z y ≤ G w - M z w := by
  have hy := hx.between hw h h'
  obtain ⟨g, fg, eg⟩ := hG.hit y (hS.first hy)
  rcases le_total g z with hz | hz
  · left
    have := hM g z x y fg.1 hz hx h hy.2.2
    have := hG.le g x (hS.up hx fg.1 hz)
    linarith
  · right
    have := hM z g y w hx.1 hz fg h' hw.2.2
    have := hG.le g w (fg.right h' hw.2.2)
    linarith

/-- `f_z` does not rise before a minimizer. -/
theorem falls (hS : S.Good) (hM : Rising S M) (hG : Top S b M G) {z u x y : ℤ} (hu : Sits S M G z u) (hx : S.Feas z x) (h : x ≤ y)
    (h' : y ≤ u) : G y - M z y ≤ G x - M z x :=
  (valley hS hM hG hx hu.1 h h').elim id fun e => e.trans (hu.2 x hx)

/-- `f_z` does not fall after a minimizer. -/
theorem rises (hS : S.Good) (hM : Rising S M) (hG : Top S b M G) {z u x y : ℤ} (hu : Sits S M G z u) (hy : S.Feas z y) (h : u ≤ x)
    (h' : x ≤ y) : G x - M z x ≤ G y - M z y :=
  (valley hS hM hG hu.1 hy h h').elim (fun e => e.trans (hu.2 y hy)) id

/-- **`I_z` is an interval.** -/
theorem sits_convex (hS : S.Good) (hM : Rising S M) (hG : Top S b M G) {z x y w : ℤ} (hx : Sits S M G z x) (hw : Sits S M G z w)
    (h : x ≤ y) (h' : y ≤ w) : Sits S M G z y :=
  ⟨hx.1.between hw.1 h h', fun v hv => (rises hS hM hG hx hw.1 h h').trans (hw.2 v hv)⟩

/-- Every row has a minimizer. -/
theorem exists_sits (hS : S.Good) {z : ℤ} (hz : S.Row z) (M : Mat) (G : ℤ → ℤ) : ∃ x, Sits S M G z x := by
  have key : ∀ k : ℕ, S.adm z + k < S.stop → ∃ x, S.Feas z x ∧ ∀ y, S.Feas z y → y ≤ S.adm z + k → G x - M z x ≤ G y - M z y := by
    intro k
    induction k with
    | zero => exact fun h => ⟨S.adm z, ⟨hz, le_rfl, by simpa using h⟩, fun y hy h' => by
        have : y = S.adm z := le_antisymm (by simpa using h') hy.2.1
        rw [this]⟩
    | succ k ih =>
      intro h
      push_cast at h
      obtain ⟨x, fx, mx⟩ := ih (by omega)
      rcases le_total (G x - M z x) (G (S.adm z + (k + 1)) - M z (S.adm z + (k + 1))) with c | c
      · refine ⟨x, fx, fun y hy h' => ?_⟩
        push_cast at h'
        rcases h'.lt_or_eq with e | e
        · exact mx y hy (by omega)
        · rw [e]; exact c
      · refine ⟨S.adm z + (k + 1), ⟨hz, by omega, h⟩, fun y hy h' => ?_⟩
        push_cast at h'
        rcases h'.lt_or_eq with e | e
        · exact c.trans (mx y hy (by omega))
        · rw [e]
  have hf := hS.full z hz
  obtain ⟨x, fx, mx⟩ := key (S.stop - 1 - S.adm z).toNat (by omega)
  exact ⟨x, fx, fun y hy => mx y hy (by have := hy.2.2; omega)⟩

/-- **Exchange of minimizers**: `x ∈ I_s`, `y ∈ I_t` for a later row `t` and an earlier `y`. Then `y ∈ I_s` and `x ∈ I_t`. -/
theorem sits_swap (hS : S.Good) (hM : Rising S M) {s t x y : ℤ} (h : Sits S M G s x) (h' : Sits S M G t y) (hs : s ≤ t) (hy : y ≤ x) :
    Sits S M G s y ∧ Sits S M G t x := by
  have f1 : S.Feas s y := hS.up h'.1 h.1.1 hs
  have f2 : S.Feas t x := h'.1.right hy h.1.2.2
  have := hM s t y x h.1.1 hs h'.1 hy h.1.2.2
  have a := h.2 y f1
  have c := h'.2 x f2
  exact ⟨⟨f1, fun v hv => by linarith [h.2 v hv]⟩, f2, fun v hv => by linarith [h'.2 v hv]⟩

/-- The two sums of an exchange of minimizers are equal. -/
theorem sits_swap_sum (hS : S.Good) (hM : Rising S M) {s t x y : ℤ} (h : Sits S M G s x) (h' : Sits S M G t y) (hs : s ≤ t)
    (hy : y ≤ x) : M s x + M t y = M s y + M t x := by
  obtain ⟨a, c⟩ := sits_swap hS hM h h' hs hy
  linarith [h.2 y a.1, a.2 x h.1, h'.2 x c.1, c.2 y h'.1]

/-- **Both ends of `I_z` do not decrease.** -/
theorem ends_up (hS : S.Good) (hM : Rising S M) {p q : ℤ → ℤ} (h : SitEnds S M G p q) : Up S p ∧ Up S q := by
  have ne : ∀ z, S.Row z → p z < q z := fun z hz => by
    obtain ⟨x, hx⟩ := exists_sits hS hz M G
    obtain ⟨a, c⟩ := (h z hz x).1 hx
    omega
  constructor <;> intro s t hs ht hst <;> by_contra hc <;> rw [not_le] at hc
  · have h1 := (h s hs (p s)).2 ⟨le_rfl, ne s hs⟩
    have h2 := (h t ht (p t)).2 ⟨le_rfl, ne t ht⟩
    have := ((h s hs _).1 (sits_swap hS hM h1 h2 hst hc.le).1).1
    omega
  · have h1 := (h s hs (q s - 1)).2 ⟨by have := ne s hs; omega, by omega⟩
    have h2 := (h t ht (q t - 1)).2 ⟨by have := ne t ht; omega, by omega⟩
    have := ((h t ht _).1 (sits_swap hS hM h1 h2 hst (by omega)).2).2
    omega

theorem ends_ne (hS : S.Good) {p q : ℤ → ℤ} (h : SitEnds S M G p q) {z : ℤ} (hz : S.Row z) : p z < q z := by
  obtain ⟨x, hx⟩ := exists_sits hS hz M G
  obtain ⟨a, c⟩ := (h z hz x).1 hx
  omega

/-! ### Winners and rows -/

/-- `b ≤ h`: the weight is at most every value of `f_z`. -/
theorem weight_le (hG : Top S b M G) {z x : ℤ} (h : S.Feas z x) : b z ≤ G x - M z x := by linarith [hG.le z x h]

/-- **The winners at `x` are the rows with `x ∈ I_z` whose minimum is the weight.** -/
theorem wins_iff (hG : Top S b M G) {z x : ℤ} : Wins S b M G z x ↔ Sits S M G z x ∧ G x - M z x = b z := by
  constructor
  · rintro ⟨h, e⟩
    exact ⟨⟨h, fun y hy => by linarith [weight_le hG hy]⟩, by linarith⟩
  · rintro ⟨h, e⟩
    exact ⟨h.1, by linarith⟩

/-- A row whose minimum is the weight wins everywhere on `I_z`. -/
theorem wins_all (hG : Top S b M G) {z x y : ℤ} (h : Wins S b M G z x) (hy : Sits S M G z y) : Wins S b M G z y := by
  have hx := (wins_iff hG).1 h
  exact (wins_iff hG).2 ⟨hy, le_antisymm ((hy.2 x h.1).trans_eq hx.2) (weight_le hG hy.1)⟩

end RangeLIS.BelowHalf.Meet
