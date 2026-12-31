import RangeLIS.PaperText.ASwitchDefs

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 2 of paper 1, "Switch trees": the procedures return the right rows

`Data`: what is given. `arg_win`, `visit_win`: the least and the greatest best row, at a column and in an interval. `build_good`,
`good_congr`, `repair_good`: the tree that is built or repaired is a switch tree.
-/

namespace RangeLIS.PaperText.Switch

open Steps

/-- What is given: `m` rows, `N` columns, "row `i` be feasible for the columns from some `j_i` on, with `j_i` non-decreasing in `i`",
(eq:crossing), and `ev` computes a single value in at most `τ` steps (it is asked for feasible pairs only). -/
structure Data (m N : ℕ) (J : ℕ → ℕ) (σ : ℕ → ℕ → ℤ) (ω : ℕ → ℤ) (ev : ℕ → ℕ → Steps ℤ) (τ : ℕ) : Prop where
  mono : ∀ i i', i ≤ i' → i' < m → J i ≤ J i'
  cross : Crossing (fun i j => i < m ∧ J i ≤ j ∧ j < N) σ
  value : ∀ i j, i < m → J i ≤ j → j < N → (ev i j).val = ω i + σ i j ∧ (ev i j).cost ≤ τ

/-- `k` is the least (`st = true`) or the greatest best row among the rows in `R` at the column `j`. -/
def Win (J : ℕ → ℕ) (σ : ℕ → ℕ → ℤ) (ω : ℕ → ℤ) (st : Bool) (R : ℕ → Prop) (j k : ℕ) : Prop :=
  if st then IsLeast {i | IsBest (rowsF J R) σ ω j i} k else IsGreatest {i | IsBest (rowsF J R) σ ω j i} k

variable {m N : ℕ} {J : ℕ → ℕ} {σ σ' : ℕ → ℕ → ℤ} {ω ω' : ℕ → ℤ} {ev ev' : ℕ → ℕ → Steps ℤ} {τ : ℕ} {st : Bool}

theorem Win.best {R : ℕ → Prop} {j k : ℕ} (h : Win J σ ω st R j k) : IsBest (rowsF J R) σ ω j k := by
  unfold Win at h; cases st <;> exact h.1

theorem Win.congr {R R' : ℕ → Prop} {j k : ℕ} (h : Win J σ ω st R j k) (e : ∀ i, J i ≤ j → (R i ↔ R' i)) : Win J σ ω st R' j k := by
  have : ∀ i, IsBest (rowsF J R) σ ω j i ↔ IsBest (rowsF J R') σ ω j i := fun i => by
    have e' : ∀ i, rowsF J R i j ↔ rowsF J R' i j := fun i => by
      unfold rowsF; exact ⟨fun h => ⟨(e i h.2).1 h.1, h.2⟩, fun h => ⟨(e i h.2).2 h.1, h.2⟩⟩
    unfold IsBest; simp only [e']
  unfold Win at *; simpa only [this] using h

/-- If no row behind is ahead, then the winner of the front part wins. -/
theorem Win.left {R₁ R₂ : ℕ → Prop} (hR : ∀ i i', R₁ i → R₂ i' → i < i') {j k : ℕ} (h : Win J σ ω st R₁ j k)
    (h' : ∀ i, R₂ i → J i ≤ j → cmp st (ω k + σ k j) (ω i + σ i j) = false) : Win J σ ω st (fun i => R₁ i ∨ R₂ i) j k := by
  have hk := h.best
  cases st
  · simp only [Win, cmp, Bool.false_eq_true, ite_false, decide_eq_false_iff_not, not_le] at *
    refine ⟨⟨⟨Or.inl hk.1.1, hk.1.2⟩, fun i hi => hi.1.elim (fun h1 => hk.2 i ⟨h1, hi.2⟩) fun h1 => (h' i h1 hi.2).le⟩, fun i hi => ?_⟩
    rcases hi.1.1 with h1 | h1
    · exact h.2 ⟨⟨h1, hi.1.2⟩, fun i' hi' => hi.2 i' ⟨Or.inl hi'.1, hi'.2⟩⟩
    · exact absurd (hi.2 k ⟨Or.inl hk.1.1, hk.1.2⟩) (not_le.2 (h' i h1 hi.1.2))
  · simp only [Win, cmp, ite_true, decide_eq_false_iff_not, not_lt] at *
    refine ⟨⟨⟨Or.inl hk.1.1, hk.1.2⟩, fun i hi => hi.1.elim (fun h1 => hk.2 i ⟨h1, hi.2⟩) fun h1 => h' i h1 hi.2⟩, fun i hi => ?_⟩
    rcases hi.1.1 with h1 | h1
    · exact h.2 ⟨⟨h1, hi.1.2⟩, fun i' hi' => hi.2 i' ⟨Or.inl hi'.1, hi'.2⟩⟩
    · exact (hR k i hk.1.1 h1).le

/-- If the winner of the part behind is ahead of all rows in front, then it wins. -/
theorem Win.right {R₁ R₂ : ℕ → Prop} (hR : ∀ i i', R₁ i → R₂ i' → i < i') {j k : ℕ} (h : Win J σ ω st R₂ j k)
    (h' : ∀ i, R₁ i → J i ≤ j → cmp st (ω i + σ i j) (ω k + σ k j) = true) : Win J σ ω st (fun i => R₁ i ∨ R₂ i) j k := by
  have hk := h.best
  cases st
  · simp only [Win, cmp, Bool.false_eq_true, ite_false, decide_eq_true_eq] at *
    refine ⟨⟨⟨Or.inr hk.1.1, hk.1.2⟩, fun i hi => hi.1.elim (fun h1 => h' i h1 hi.2) fun h1 => hk.2 i ⟨h1, hi.2⟩⟩, fun i hi => ?_⟩
    rcases hi.1.1 with h1 | h1
    · exact (hR i k h1 hk.1.1).le
    · exact h.2 ⟨⟨h1, hi.1.2⟩, fun i' hi' => hi.2 i' ⟨Or.inr hi'.1, hi'.2⟩⟩
  · simp only [Win, cmp, ite_true, decide_eq_true_eq] at *
    refine ⟨⟨⟨Or.inr hk.1.1, hk.1.2⟩, fun i hi => hi.1.elim (fun h1 => (h' i h1 hi.2).le) fun h1 => hk.2 i ⟨h1, hi.2⟩⟩, fun i hi => ?_⟩
    rcases hi.1.1 with h1 | h1
    · exact absurd (hi.2 k ⟨Or.inr hk.1.1, hk.1.2⟩) (not_le.2 (h' i h1 hi.1.2))
    · exact h.2 ⟨⟨h1, hi.1.2⟩, fun i' hi' => hi.2 i' ⟨Or.inr hi'.1, hi'.2⟩⟩

theorem cmp_mono {v v' u u' : ℤ} (h1 : u ≤ v) (h2 : v' ≤ u') (h : cmp st v v' = true) : cmp st u u' = true := by
  cases st <;> simp only [cmp, Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq] at * <;> omega

/-- "By `lem:winners` for the two halves as rows, the right half stays ahead after a switch." Here from (eq:crossing) directly. -/
theorem stays (D : Data m N J σ ω ev τ) {a c b j j' k k' : ℕ} (hb : b < m) (hj : j ≤ j') (hN : j' < N)
    (h1 : IsBest (rowsF J (seg a c)) σ ω j k) (h2 : IsBest (rowsF J (seg (c + 1) b)) σ ω j k')
    {i : ℕ} (hi : seg a c i) (h : cmp st (ω k + σ k j) (ω k' + σ k' j) = true) :
    cmp st (ω i + σ i j') (ω k' + σ k' j') = true := by
  have hk' := h2.1.1
  have hlt : i < k' := by have := hi.2; have := hk'.1; omega
  have hkm : k' < m := by have := hk'.2; omega
  have f1 : J i ≤ j := (D.mono i k' hlt.le hkm).trans h2.1.2
  have h3 := h1.2 i ⟨hi, f1⟩
  rcases hj.eq_or_lt with rfl | hj
  · exact cmp_mono h3 le_rfl h
  · have := D.cross.ineq i k' j j' hlt hj ⟨by omega, by omega, hN⟩ ⟨hkm, h2.1.2, by omega⟩
    cases st <;> simp only [cmp, Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq] at * <;> omega

/-- The condition of the switch that `arg` looks at, in terms of best rows of the halves. -/
theorem maxAt_cmp {R₁ R₂ : ℕ → Prop} {j k k' : ℕ} (h1 : IsBest (rowsF J R₁) σ ω j k) (h2 : IsBest (rowsF J R₂) σ ω j k') :
    (if st then maxAt (rowsF J R₁) σ ω j < maxAt (rowsF J R₂) σ ω j else maxAt (rowsF J R₁) σ ω j ≤ maxAt (rowsF J R₂) σ ω j) ↔
      cmp st (ω k + σ k j) (ω k' + σ k' j) = true := by
  rw [h1.maxAt_eq, h2.maxAt_eq]
  cases st <;> simp [cmp]

theorem good_switch {s s' : ℕ} {l r : SwT} {a b : ℕ} (h : (SwT.node s s' l r).Good J N σ ω a b) (st : Bool) :
    IsFirst N (J ((a + b) / 2 + 1)) (fun j => if st then maxAt (rowsF J (seg a ((a + b) / 2))) σ ω j < maxAt (rowsF J (seg ((a + b) / 2 + 1) b)) σ ω j
      else maxAt (rowsF J (seg a ((a + b) / 2))) σ ω j ≤ maxAt (rowsF J (seg ((a + b) / 2 + 1) b)) σ ω j) (if st then s' else s) := by
  cases st
  · simpa using h.2.1
  · simpa using h.2.2.1

/-- **A column.** Going down the tree finds the least and the greatest best row. -/
theorem arg_win (D : Data m N J σ ω ev τ) (st : Bool) : ∀ (t : SwT) (a b j : ℕ), t.Good J N σ ω a b → b < m → J a ≤ j → j < N →
    Win J σ ω st (seg a b) j (arg st t a b j).val
  | .leaf, a, b, j, h, hb, hj, hN => by
    obtain rfl : a = b := h
    have h0 : ∀ i, IsBest (rowsF J (seg a a)) σ ω j i ↔ i = a := fun i => by
      constructor
      · intro h; have := h.1.1; unfold seg at this; omega
      · rintro rfl
        refine ⟨⟨⟨le_rfl, le_rfl⟩, hj⟩, fun i' h => ?_⟩
        have := h.1; unfold seg at this
        obtain rfl : i' = i := by omega
        exact le_rfl
    cases st <;> simp [Win, arg, h0, IsLeast, IsGreatest, lowerBounds, upperBounds]
  | .node s s' l r, a, b, j, h, hb, hj, hN => by
    have hsw := good_switch h st
    obtain ⟨hab, -, -, hl, hr⟩ := h
    have hw := arg_win D st l a ((a + b) / 2) j hl (by omega) hj hN
    have hR : ∀ i i', seg a ((a + b) / 2) i → seg ((a + b) / 2 + 1) b i' → i < i' := fun i i' h h' => by unfold seg at *; omega
    have hU : ∀ i, (seg a ((a + b) / 2) i ∨ seg ((a + b) / 2 + 1) b i) ↔ seg a b i := fun i => by unfold seg; omega
    simp only [arg, val_bind, val_ite]
    obtain ⟨q, hq⟩ : ∃ q, (if st = true then s' else s) = q := ⟨_, rfl⟩
    rw [hq] at hsw ⊢
    by_cases hc : j < q
    · rw [ite_eq_left hc]
      refine (hw.left hR fun i hi hij => ?_).congr fun i _ => hU i
      have hjr : J ((a + b) / 2 + 1) ≤ j := (D.mono _ i hi.1 (by have := hi.2; omega)).trans hij
      have hw' := arg_win D st r ((a + b) / 2 + 1) b j hr hb hjr hN
      have hn := hsw.2 j hjr hc
      simp only at hn
      rw [maxAt_cmp hw.best hw'.best, Bool.not_eq_true] at hn
      by_contra hcon
      rw [Bool.not_eq_false] at hcon
      rw [cmp_mono le_rfl (hw'.best.2 i ⟨hi, hij⟩) hcon] at hn
      exact absurd hn (by simp)
    · rw [ite_eq_right hc]
      obtain ⟨h1, -⟩ := hsw
      rcases h1 with ⟨h1, h2, h3⟩ | h1
      · have hjq : q ≤ j := not_lt.1 hc
        have hw' := arg_win D st r ((a + b) / 2 + 1) b j hr hb (h2.trans hjq) hN
        have g1 := arg_win D st l a ((a + b) / 2) q hl (by omega) ((D.mono _ _ (by omega) (by omega)).trans h2) h1
        have g2 := arg_win D st r ((a + b) / 2 + 1) b q hr hb h2 h1
        rw [maxAt_cmp g1.best g2.best] at h3
        refine (hw'.right hR fun i hi hij => ?_).congr fun i _ => hU i
        have g3 := stays D hb hjq hN g1.best g2.best hi h3
        have g4 := g2.best.1
        exact cmp_mono le_rfl (hw'.best.2 _ ⟨g4.1, g4.2.trans hjq⟩) g3
      · omega

/-- The tests of the binary search. -/
theorem ahead_val (D : Data m N J σ ω ev τ) (st : Bool) {l r : SwT} {a b : ℕ} (hl : l.Good J N σ ω a ((a + b) / 2))
    (hr : r.Good J N σ ω ((a + b) / 2 + 1) b) (hab : a < b) (hb : b < m) {j : ℕ} (hj : J ((a + b) / 2 + 1) ≤ j) (hN : j < N) :
    ∃ k k', IsBest (rowsF J (seg a ((a + b) / 2))) σ ω j k ∧ IsBest (rowsF J (seg ((a + b) / 2 + 1) b)) σ ω j k' ∧
      (ahead ev st l r a b j).val = cmp st (ω k + σ k j) (ω k' + σ k' j) := by
  have g1 := (arg_win D st l a ((a + b) / 2) j hl (by omega) ((D.mono _ _ (by omega) (by omega)).trans hj) hN).best
  have g2 := (arg_win D st r ((a + b) / 2 + 1) b j hr hb hj hN).best
  refine ⟨_, _, g1, g2, ?_⟩
  have e1 := (D.value _ j (by have := g1.1.1.2; omega) g1.1.2 hN).1
  have e2 := (D.value _ j (by have := g2.1.1.2; omega) g2.1.2 hN).1
  simp only [ahead, ask, val_bind, val_pure, e1, e2]

/-- The binary search finds the switch. -/
theorem search_first (D : Data m N J σ ω ev τ) (st : Bool) {l r : SwT} {a b : ℕ} (hl : l.Good J N σ ω a ((a + b) / 2))
    (hr : r.Good J N σ ω ((a + b) / 2 + 1) b) (hab : a < b) (hb : b < m) :
    IsFirst N (J ((a + b) / 2 + 1)) (fun j => if st then maxAt (rowsF J (seg a ((a + b) / 2))) σ ω j < maxAt (rowsF J (seg ((a + b) / 2 + 1) b)) σ ω j
      else maxAt (rowsF J (seg a ((a + b) / 2))) σ ω j ≤ maxAt (rowsF J (seg ((a + b) / 2 + 1) b)) σ ω j)
      (TreeAlg.searchS (ahead ev st l r a b) (J ((a + b) / 2 + 1)) N).val := by
  set lo := J ((a + b) / 2 + 1)
  have key : ∀ j, lo ≤ j → j < N → ((if st then maxAt (rowsF J (seg a ((a + b) / 2))) σ ω j < maxAt (rowsF J (seg ((a + b) / 2 + 1) b)) σ ω j
      else maxAt (rowsF J (seg a ((a + b) / 2))) σ ω j ≤ maxAt (rowsF J (seg ((a + b) / 2 + 1) b)) σ ω j) ↔
      (ahead ev st l r a b j).val = true) := fun j h1 h2 => by
    obtain ⟨k, k', g1, g2, e⟩ := ahead_val D st hl hr hab hb h1 h2
    rw [e]; exact maxAt_cmp g1 g2
  rcases Nat.lt_or_ge N lo with hlo | hlo
  · have e : (TreeAlg.searchS (ahead ev st l r a b) lo N).val = N := by
      rw [TreeAlg.searchS]; simp [show ¬ lo < N by omega]
    rw [e]; exact ⟨Or.inr rfl, fun j h1 h2 => by omega⟩
  · rw [(TreeAlg.searchS_spec _ lo N ((Finset.range N).sup fun i => (ahead ev st l r a b i).cost) (N - lo)
      (fun i _ hi => Finset.le_sup (f := fun i => (ahead ev st l r a b i).cost) (Finset.mem_range.2 hi)) le_rfl).1]
    obtain ⟨h1, h2, h3, h4⟩ := bsearch_spec (fun i => (ahead ev st l r a b i).val) hlo (fun x y hx hxy hy h => by
      obtain ⟨k, k', g1, g2, e⟩ := ahead_val D st hl hr hab hb hx (by omega)
      obtain ⟨i, i', g3, g4, e'⟩ := ahead_val D st hl hr hab hb (hx.trans hxy) hy
      rw [e] at h
      rw [e']
      exact cmp_mono le_rfl (g4.2 k' ⟨g2.1.1, g2.1.2.trans hxy⟩) (stays D hb hxy hy g1 g2 g3.1.1 h))
    refine ⟨?_, fun j hj hj' hP => ?_⟩
    · rcases h2.lt_or_eq with h5 | h5
      · exact Or.inl ⟨h5, h1, (key _ h1 h5).2 (h3 h5)⟩
      · exact Or.inr h5
    · have := h4 j hj hj'
      rw [(key j hj (by omega)).1 hP] at this
      exact absurd this (by simp)

theorem link_good (D : Data m N J σ ω ev τ) {l r : SwT} {a b : ℕ} (hl : l.Good J N σ ω a ((a + b) / 2))
    (hr : r.Good J N σ ω ((a + b) / 2 + 1) b) (hab : a < b) (hb : b < m) : (link J N ev l r a b).val.Good J N σ ω a b := by
  have h1 := search_first D false hl hr hab hb
  have h2 := search_first D true hl hr hab hb
  simp only [Bool.false_eq_true, ite_false, ite_true] at h1 h2
  exact ⟨hab, h1, h2, hl, hr⟩

/-- **The build** gives a switch tree. -/
theorem build_good (D : Data m N J σ ω ev τ) : ∀ (d a b : ℕ), b - a ≤ d → a ≤ b → b < m → (build J N ev a b).val.Good J N σ ω a b := by
  intro d
  induction d with
  | zero =>
    intro a b h1 h2 h3
    rw [build]; simp only [show ¬ a < b by omega, ite_false, val_bind, val_pure]
    exact show a = b by omega
  | succ d ih =>
    intro a b h1 h2 h3
    rw [build]
    by_cases hab : a < b
    · simp only [hab, ite_true, val_bind]
      exact link_good D (ih _ _ (by omega) (by omega) (by omega)) (ih _ _ (by omega) (by omega) h3) hab h3
    · simp only [hab, ite_false, val_bind, val_pure]
      exact show a = b by omega

end RangeLIS.PaperText.Switch
