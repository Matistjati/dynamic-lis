import RangeLIS.PaperText.JSpec

/-!
# One live maximum of the text: "If there are two, then no row is in both", and the new contact

* `bothT`: `eq:both`. `no_firstT`, `no_secondT`: the first and the second kind (a section of an earlier version of the text, "The new slack"), in the words of the library's contract.
* `lowestT_spec`: the columns are cut into at most five parts; the best of their nearest columns is a minimum over all columns.  `newContactT_spec`: `eq:newcontact`, value and steps.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Dual
open RangeLIS.BelowHalf.Meet
open DynLIS.CubeOuter (Price lg)

variable {B : Base} {n κ K : ℕ} {S : Shape} {M M' : Mat} {b b' G G' u p' q' α β : ℤ → ℤ} {E : Event} {A : ℤ → ℤ → Prop}
  {m' : ℤ → ℤ → Steps ℤ}

/-! ### No row is in both intervals -/

/-- **`eq:both`**, in the lower state: "Let `s < s'` and `y' < y` with `y ∈ I(s)`, `y' ∈ I(s')`, and let `(s,y),(s',y') ∈ A`. Then `y' ∈ I(s)`, `y ∈ I(s')`, and `(s,y'),(s',y) ∈ A`." -/
theorem bothT (hS : S.Good) (hM : Rising S M) (hM' : Rising S M') (hE : Edit S M M' A) {s t x y : ℤ} (hx : Sits S M G s x) (hy : Sits S M G t y)
    (ax : A s x) (ay : A t y) (hst : s ≤ t) (h : y ≤ x) : (Sits S M G s y ∧ Sits S M G t x) ∧ A s y ∧ A t x := by
  obtain ⟨h1, h2⟩ := sits_swap hS hM hx hy hst h
  have sum := sits_swap_sum hS hM hx hy hst h
  have mono := hM' s t y x hx.1.1 hst hy.1 h hx.1.2.2
  rw [hE.gain s x ax, hE.gain t y ay] at mono
  have g1 : A s y := by
    by_contra hc
    rw [hE.same s y h1.1 hc] at mono
    by_cases hd : A t x
    · rw [hE.gain t x hd] at mono; omega
    · rw [hE.same t x h2.1 hd] at mono; omega
  have g2 : A t x := by
    by_contra hd
    rw [hE.gain s y g1, hE.same t x h2.1 hd] at mono; omega
  exact ⟨⟨h1, h2⟩, g1, g2⟩

/-- "**First kind.** Let `y₁, y₂ ∈ I(s) ∩ A_s`, with `J` between them": then one of them is in `J`.  `J` is given by "some best row of the lower state gains". -/
theorem no_firstT (hS : S.Good) (hM : Rising S M) (hM' : Rising S M') (hE : Edit S M M' A) (hG : Top S b M G) {J : ℤ → Prop}
    (hJ : ∀ x, S.Col x → (J x ↔ ∃ t, Wins S b M G t x ∧ A t x)) {s y₁ y₂ y : ℤ} (h1 : Sits S M G s y₁) (h2 : Sits S M G s y₂) (a1 : A s y₁) (a2 : A s y₂)
    (l1 : y₁ < y) (l2 : y < y₂) (hy : J y) : J y₁ ∨ J y₂ := by
  have cy : S.Col y := hS.first (h1.1.between h2.1 l1.le l2.le)
  obtain ⟨t, wt, at'⟩ := (hJ y cy).1 hy
  have st := ((wins_iff hG).1 wt).1
  rcases le_total t s with c | c
  · obtain ⟨⟨i, -⟩, k, -⟩ := bothT hS hM hM' hE st h1 at' a1 c l1.le
    exact Or.inl ((hJ _ (hS.first h1.1)).2 ⟨t, wins_all hG wt i, k⟩)
  · obtain ⟨⟨-, i⟩, -, k⟩ := bothT hS hM hM' hE h2 st a2 at' c l2.le
    exact Or.inr ((hJ _ (hS.first h2.1)).2 ⟨t, wins_all hG wt i, k⟩)

/-- "**Second kind.** Let `y₁, y₂ ∈ J` with `y₁ < c₀(s)` and `y₂ > c₁(s)`": this is impossible. -/
theorem no_secondT (hS : S.Good) (hM : Rising S M) (hM' : Rising S M') (hE : Edit S M M' A) (hA : MaskEnds S A α β) (hG : Top S b M G) {J : ℤ → Prop}
    (hJ : ∀ x, S.Col x → (J x ↔ ∃ t, Wins S b M G t x ∧ A t x)) {s y₁ y₂ : ℤ} (hs : S.Row s) (c1 : S.Col y₁) (c2 : S.Col y₂) (j1 : J y₁) (j2 : J y₂)
    (l1 : y₁ < α s) (l2 : β s ≤ y₂) : False := by
  obtain ⟨r, wr, ar⟩ := (hJ y₁ c1).1 j1
  obtain ⟨t, wt, at'⟩ := (hJ y₂ c2).1 j2
  have er := (hA.mem r wr.1.1 _).1 ar
  have et := (hA.mem t wt.1.1 _).1 at'
  have le := hA.le s hs
  have rs : s < r := by
    by_contra c
    have := hA.low r s wr.1.1 hs (not_lt.1 c); omega
  have ts : t < s := by
    by_contra c
    have := hA.high s t hs wt.1.1 (not_lt.1 c); omega
  obtain ⟨-, k, -⟩ := bothT hS hM hM' hE ((wins_iff hG).1 wt).1 ((wins_iff hG).1 wr).1 at' ar (ts.trans rs).le (by omega)
  have := (hA.mem t wt.1.1 _).1 k
  have := hA.low t s wt.1.1 hs ts.le
  omega

/-! ### At most five columns -/

variable {c₁ c₂ c₃ c₄ t : ℤ}

/-- The next cut: no cut is between `a` and it. -/
theorem cutT_spec {a : ℤ} (h : a < t) : a < nextCutT c₁ c₂ c₃ c₄ t a ∧ nextCutT c₁ c₂ c₃ c₄ t a ≤ t ∧
    (∀ c ∈ ({c₁, c₂, c₃, c₄} : Finset ℤ), c ≤ a ∨ nextCutT c₁ c₂ c₃ c₄ t a ≤ c) ∧
    (nextCutT c₁ c₂ c₃ c₄ t a = t ∨ nextCutT c₁ c₂ c₃ c₄ t a ∈ ({c₁, c₂, c₃, c₄} : Finset ℤ)) := by
  simp only [nextCutT, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> split_ifs <;> omega

/-- **The least value over all columns from `a` on**, if on each part without a cut the column nearest to `w` is the best. -/
theorem lowestT_spec {f : ℤ → Steps ℤ} {φ : ℤ → ℤ} {a₀ w : ℤ} (hf : ∀ x, a₀ ≤ x → x < t → (f x).val = φ x ∧ (f x).cost ≤ K)
    (part : ∀ a e, a₀ ≤ a → e ≤ t → (∀ c ∈ ({c₁, c₂, c₃, c₄} : Finset ℤ), c ≤ a ∨ e ≤ c) → ∀ y, a ≤ y → y < e → φ (max a (min w (e - 1))) ≤ φ y) :
    ∀ (d : ℕ) (a : ℤ), a₀ ≤ a → (({c₁, c₂, c₃, c₄} : Finset ℤ).filter fun c => a < c ∧ c < t).card < d → let r := lowestT f c₁ c₂ c₃ c₄ t w d a;
      (a < t → ∃ p, r.val = some p ∧ p.1 = φ p.2 ∧ (a ≤ p.2 ∧ p.2 < t) ∧ ∀ y, a ≤ y → y < t → φ p.2 ≤ φ y) ∧ (t ≤ a → r.val = none) ∧ r.cost ≤ (K + 1) * d + 1 := by
  intro d
  induction d with
  | zero => intro a _ h; exact absurd h (Nat.not_lt_zero _)
  | succ d ih =>
    intro a ha hd
    by_cases hat : t ≤ a
    · simp only [lowestT, ite_eq_left hat, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
      exact ⟨fun h => absurd h (not_lt.2 hat), fun _ => trivial, by omega⟩
    · have hat := not_le.1 hat
      obtain ⟨k1, k2, k3, k4⟩ := cutT_spec (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄) hat
      have best := part a _ ha k2 k3
      simp only [lowestT, ite_eq_right (not_le.2 hat), val_bind, cost_bind, cost_tick, val_pure, cost_pure]
      revert k1 k2 k3 k4 best
      generalize nextCutT c₁ c₂ c₃ c₄ t a = e
      intro k1 k2 k3 k4 best
      obtain ⟨f1, f2⟩ := hf (max a (min w (e - 1))) (by omega) (by omega)
      have less : t ≤ e ∨ (({c₁, c₂, c₃, c₄} : Finset ℤ).filter fun c => e < c ∧ c < t).card < d := by
        rcases k4 with h | h
        · exact Or.inl h.ge
        by_cases h' : t ≤ e
        · exact Or.inl h'
        refine Or.inr (lt_of_lt_of_le (Finset.card_lt_card ?_) (Nat.lt_succ_iff.1 hd))
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun c hc => ?_, fun he => ?_⟩
        · rw [Finset.mem_filter] at hc ⊢; exact ⟨hc.1, by omega⟩
        · have : e ∈ ({c₁, c₂, c₃, c₄} : Finset ℤ).filter fun c => a < c ∧ c < t := Finset.mem_filter.2 ⟨h, by omega⟩
          rw [← he, Finset.mem_filter] at this; omega
      have rest : (e < t → ∃ p, (lowestT f c₁ c₂ c₃ c₄ t w d e).val = some p ∧ p.1 = φ p.2 ∧ (e ≤ p.2 ∧ p.2 < t) ∧ ∀ y, e ≤ y → y < t → φ p.2 ≤ φ y) ∧
          (t ≤ e → (lowestT f c₁ c₂ c₃ c₄ t w d e).val = none) ∧ (lowestT f c₁ c₂ c₃ c₄ t w d e).cost ≤ (K + 1) * d + 1 := by
        rcases less with h | h
        · refine ⟨fun h' => absurd h' (not_lt.2 h), fun _ => ?_, ?_⟩
          · cases d <;> simp [lowestT, h]
          · cases d <;> simp [lowestT, h]
        · exact ih e (by omega) h
      revert rest
      generalize lowestT f c₁ c₂ c₃ c₄ t w d e = o
      rintro ⟨r1, r2, r3⟩
      refine ⟨fun _ => ?_, fun h => absurd h (not_le.2 hat), by rw [Nat.mul_succ]; omega⟩
      rw [f1]
      by_cases he : e < t
      · obtain ⟨p, p1, p2, p3, p4⟩ := r1 he
        rw [p1]
        by_cases hv : φ (max a (min w (e - 1))) ≤ p.1
        · simp only [ite_eq_left hv]
          refine ⟨_, rfl, rfl, ⟨by simp only; omega, by simp only; omega⟩, fun y y1 y2 => ?_⟩
          by_cases hy : y < e
          · exact best y y1 hy
          · exact hv.trans (p2.le.trans (p4 y (not_lt.1 hy) y2))
        · simp only [ite_eq_right hv]
          refine ⟨_, rfl, p2, ⟨by omega, p3.2⟩, fun y y1 y2 => ?_⟩
          by_cases hy : y < e
          · have := best y y1 hy; omega
          · exact p4 y (not_lt.1 hy) y2
      · rw [r2 (not_lt.1 he)]
        exact ⟨_, rfl, rfl, ⟨by simp only; omega, by simp only; omega⟩, fun y y1 y2 => best y y1 (by omega)⟩

/-! ### The new contact -/

/-- The cost of `newContactT`. -/
def contactCT (n κ K : ℕ) : ℕ := K + 2 * κ + ((K + κ + 1) * 5 + 1) + (κ + (K + κ) + two n (K + κ))

/-- **`eq:newcontact`**: the ends of `I'(s)` for every row `s`.  `x` reads the old witness, `M`, `G` are the old and `M'`, `G'` the new state. -/
theorem newContactT_spec (F : Fr B n κ S) {x g' : ℤ → Steps ℤ} {J : ℤ × ℤ} (hM : Rising S M) (hG : Top S b M G) (hM' : Rising S M')
    (hG' : Top S b' M' G') (V' : Sees S κ K M' G' m' g') (hI : SitEnds S M' G' p' q') (D : Marks E κ S A α β)
    (T : Tame S M G M' G' J.1 (J.2 + 1) α β) (hx : ∀ z, S.Row z → (x z).val = u z ∧ (x z).cost ≤ K) (sit : ∀ z, S.Row z → Sits S M G z (u z)) :
    Rows S (contactCT n κ K) M' G' p' q' (newContactT B m' g' x E J) := by
  refine ⟨hI, fun z hz => ?_⟩
  obtain ⟨x1, x2⟩ := hx z hz
  obtain ⟨a1, a2⟩ := F.adm z hz
  obtain ⟨r1, r2⟩ := D.rows z hz
  have hs := sit z hz
  obtain ⟨-, f1, f2⟩ := F.feas.1 hs.1
  have rd := fun y (h1 : S.adm z ≤ y) (h2 : y < B.x1 + 1) => gapAt_spec F V' (F.feas.2 ⟨hz, h1, by omega⟩)
  have part : ∀ a e, S.adm z ≤ a → e ≤ B.x1 + 1 → (∀ c ∈ ({J.1, J.2 + 1, α z, β z} : Finset ℤ), c ≤ a ∨ e ≤ c) → ∀ y, a ≤ y → y < e →
      G' (max a (min (u z) (e - 1))) - M' z (max a (min (u z) (e - 1))) ≤ G' y - M' z y := by
    intro a e ha he hc y y1 y2
    have he' : e ≤ S.stop := by rw [F.stop_eq]; exact he
    have low := clamp_min F.good hM hG hs ha he' y1 y2
    obtain ⟨m1, m2⟩ := clamp_mem (x := u z) (y1.trans_lt y2)
    change G' (clamp (u z) a e) - M' z (clamp (u z) a e) ≤ _
    have fc : S.Feas z (clamp (u z) a e) := ⟨hz, ha.trans m1, m2.trans_le he'⟩
    have fy : S.Feas z y := ⟨hz, ha.trans y1, y2.trans_le he'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    rcases le_total (clamp (u z) a e) y with h | h
    · have := T z _ _ fc fy h (by omega) (by omega) (by omega) (by omega); omega
    · have := T z _ _ fy fc h (by omega) (by omega) (by omega) (by omega); omega
  obtain ⟨o1, -, o3⟩ := lowestT_spec (φ := fun y => G' y - M' z y) rd part 5 (S.adm z) le_rfl
    (lt_of_le_of_lt ((Finset.card_filter_le _ _).trans Finset.card_le_four) (by norm_num))
  obtain ⟨p, p1, -, ⟨p3, p4⟩, p5⟩ := o1 (by omega)
  have new : Sits S M' G' z p.2 := ⟨F.feas.2 ⟨hz, p3, by omega⟩, fun y hy => by
    obtain ⟨-, h1, h2⟩ := F.feas.1 hy; exact p5 y h1 (by omega)⟩
  obtain ⟨s1, s2⟩ := span_spec F hM' hG' V' hI hz new
  simp only [newContactT, val_bind, cost_bind, x1, a1, r1, p1, Option.getD_some]
  exact ⟨s1, by unfold contactCT; omega⟩

end RangeLIS.PaperText.Below
