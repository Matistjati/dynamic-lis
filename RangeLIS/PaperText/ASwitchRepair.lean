import RangeLIS.PaperText.ASwitchVal

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 2 of paper 1, "Switch trees": an interval of rows, and the repair

`visit_win`: the best rows in an interval. `good_congr`: "If a node has no seam between two of its rows, then all differences between
its values stay the same, and with them its switches." `repair_good`: the repaired tree is a switch tree for the new values.
-/

namespace RangeLIS.PaperText.Switch

open Steps

variable {m N : ℕ} {J : ℕ → ℕ} {σ σ' : ℕ → ℕ → ℤ} {ω ω' : ℕ → ℤ} {ev ev' : ℕ → ℕ → Steps ℤ} {τ τ' : ℕ} {st : Bool}

theorem ask_win (D : Data m N J σ ω ev τ) (st : Bool) {t : SwT} {a b j : ℕ} (h : t.Good J N σ ω a b) (hb : b < m) (hj : J a ≤ j) (hN : j < N) :
    Win J σ ω st (seg a b) j (ask ev st t a b j).val.2 ∧
      (ask ev st t a b j).val.1 = ω (ask ev st t a b j).val.2 + σ (ask ev st t a b j).val.2 j := by
  have g := arg_win D st t a b j h hb hj hN
  exact ⟨g, (D.value _ j (by have := g.best.1.1.2; omega) g.best.1.2 hN).1⟩

/-- What `visit` returns. -/
def Res (J : ℕ → ℕ) (σ : ℕ → ℕ → ℤ) (ω : ℕ → ℤ) (st : Bool) (R : ℕ → Prop) (j : ℕ) : Option (ℤ × ℕ) → Prop
  | none => ∀ i, R i → ¬ J i ≤ j
  | some x => Win J σ ω st R j x.2 ∧ x.1 = ω x.2 + σ x.2 j

theorem Res.congr {R R' : ℕ → Prop} (e : ∀ i, R i ↔ R' i) {j : ℕ} : ∀ {x : Option (ℤ × ℕ)}, Res J σ ω st R j x → Res J σ ω st R' j x
  | none, h => fun i hi => h i ((e i).2 hi)
  | some x, h => ⟨h.1.congr fun i _ => e i, h.2⟩

theorem Res.pick {R₁ R₂ : ℕ → Prop} (hR : ∀ i i', R₁ i → R₂ i' → i < i') {j : ℕ} : ∀ {x y : Option (ℤ × ℕ)}, Res J σ ω st R₁ j x →
    Res J σ ω st R₂ j y → Res J σ ω st (fun i => R₁ i ∨ R₂ i) j (pick st x y)
  | none, none, h, h' => fun i hi => hi.elim (h i) (h' i)
  | none, some y, h, h' => ⟨h'.1.right hR fun i hi hij => absurd hij (h i hi), h'.2⟩
  | some x, none, h, h' => ⟨h.1.left hR fun i hi hij => absurd hij (h' i hi), h.2⟩
  | some x, some y, h, h' => by
    simp only [Switch.pick]
    split_ifs with hc
    · refine ⟨h'.1.right hR fun i hi hij => ?_, h'.2⟩
      rw [h.2, h'.2] at hc
      exact cmp_mono (h.1.best.2 i ⟨hi, hij⟩) le_rfl hc
    · refine ⟨h.1.left hR fun i hi hij => ?_, h.2⟩
      by_contra hcon
      rw [Bool.not_eq_false] at hcon
      rw [h.2, h'.2] at hc
      exact hc (cmp_mono le_rfl (h'.1.best.2 i ⟨hi, hij⟩) hcon)

/-- **An interval of rows** `p, …, q`. -/
theorem visit_win (D : Data m N J σ ω ev τ) (st : Bool) (p q j : ℕ) (hN : j < N) : ∀ (t : SwT) (a b : ℕ), t.Good J N σ ω a b → b < m →
    a ≤ b → Res J σ ω st (fun i => seg a b i ∧ seg p q i) j (visit J ev st p q j t a b).val := by
  intro t
  induction t with
  | leaf =>
    intro a b h hb hab
    obtain rfl : a = b := h
    unfold visit
    split_ifs with h1 h2 h3
    · intro i hi; unfold seg at hi; omega
    · simp only [val_bind, val_pure]
      obtain ⟨g1, g2⟩ := ask_win D st (t := .leaf) (a := a) (b := a) rfl hb h3 hN
      exact ⟨g1.congr fun i _ => by unfold seg; omega, g2⟩
    · simp only [val_bind, val_pure]
      intro i hi hij
      have := D.mono a i hi.1.1 (by have := hi.1.2; omega)
      omega
    · omega
  | node s s' l r ihl ihr =>
    intro a b h hb hab
    unfold visit
    split_ifs with h1 h2 h3
    · intro i hi; unfold seg at hi; omega
    · simp only [val_bind, val_pure]
      obtain ⟨g1, g2⟩ := ask_win D st h hb h3 hN
      exact ⟨g1.congr fun i _ => by unfold seg; omega, g2⟩
    · simp only [val_bind, val_pure]
      intro i hi hij
      have := D.mono a i hi.1.1 (by have := hi.1.2; omega)
      omega
    · obtain ⟨hab', -, -, hl, hr⟩ := h
      have g1 := ihl a ((a + b) / 2) hl (by omega) (by omega)
      have g2 := ihr ((a + b) / 2 + 1) b hr hb (by omega)
      simp only [val_bind, val_pure]
      exact (g1.pick (fun i i' h h' => by unfold seg at h h'; omega) g2).congr fun i => by unfold seg; omega

/-! ### Seams -/

/-- "We call a pair of neighbouring rows a *seam* if the difference of their values changes at some column where both are feasible."
The pair is `i, i+1`; both are feasible from column `J (i+1)` on. -/
def Seam (J : ℕ → ℕ) (N : ℕ) (σ σ' : ℕ → ℕ → ℤ) (ω ω' : ℕ → ℤ) (i : ℕ) : Prop :=
  ∃ j, j < N ∧ J i ≤ j ∧ J (i + 1) ≤ j ∧
    (ω' (i + 1) + σ' (i + 1) j) - (ω' i + σ' i j) ≠ (ω (i + 1) + σ (i + 1) j) - (ω i + σ i j)

/-- Without a seam between them, all differences stay the same. -/
theorem diff_eq (hJ : ∀ i i', i ≤ i' → i' < m → J i ≤ J i') {a b : ℕ} (hb : b < m) (hs : ∀ i, a ≤ i → i < b → ¬ Seam J N σ σ' ω ω' i)
    {j : ℕ} (hN : j < N) {i : ℕ} (ha : a ≤ i) : ∀ d, i + d ≤ b → J (i + d) ≤ j →
    (ω' (i + d) + σ' (i + d) j) - (ω' i + σ' i j) = (ω (i + d) + σ (i + d) j) - (ω i + σ i j)
  | 0, _, _ => by simp
  | d + 1, h1, h2 => by
    have h3 : J (i + d) ≤ j := (hJ _ _ (by omega) (by omega)).trans h2
    have h4 := diff_eq hJ hb hs hN ha d (by omega) h3
    have h5 := hs (i + d) (by omega) (by omega)
    unfold Seam at h5; push Not at h5
    have h6 := h5 j hN h3 h2
    rw [← Nat.add_assoc]; omega

theorem best_congr (hJ : ∀ i i', i ≤ i' → i' < m → J i ≤ J i') {a b : ℕ} (hb : b < m) (hs : ∀ i, a ≤ i → i < b → ¬ Seam J N σ σ' ω ω' i)
    {j : ℕ} (hN : j < N) {R : ℕ → Prop} (hR : ∀ i, R i → seg a b i) {k : ℕ} (h : IsBest (rowsF J R) σ ω j k) : IsBest (rowsF J R) σ' ω' j k := by
  refine ⟨h.1, fun i hi => ?_⟩
  have h1 := h.2 i hi
  have hk := hR k h.1.1
  have hi' := hR i hi.1
  rcases le_total i k with hik | hik
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
    have := diff_eq hJ hb hs hN hi'.1 d hk.2 h.1.2
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
    have := diff_eq hJ hb hs hN hk.1 d hi'.2 hi.2
    omega

theorem IsFirst.congr {lo s : ℕ} {P P' : ℕ → Prop} (h : ∀ j, lo ≤ j → j < N → (P j ↔ P' j)) (hs : IsFirst N lo P s) : IsFirst N lo P' s := by
  obtain ⟨h1, h2⟩ := hs
  refine ⟨h1.imp_left fun ⟨a1, a2, a3⟩ => ⟨a1, a2, (h s a2 a1).1 a3⟩, fun j hj hj' hp => h2 j hj hj' ((h j hj ?_).2 hp)⟩
  rcases h1 with h1 | h1 <;> omega

/-- "If a node has no seam between two of its rows, then all differences between its values stay the same, and with them its switches." -/
theorem good_congr (D : Data m N J σ ω ev τ) : ∀ (t : SwT) (a b : ℕ), t.Good J N σ ω a b → b < m →
    (∀ i, a ≤ i → i < b → ¬ Seam J N σ σ' ω ω' i) → t.Good J N σ' ω' a b
  | .leaf, _, _, h, _, _ => h
  | .node s s' l r, a, b, ⟨hab, h1, h2, hl, hr⟩, hb, hs => by
    have key : ∀ j, J ((a + b) / 2 + 1) ≤ j → j < N → ∃ k k', IsBest (rowsF J (seg a ((a + b) / 2))) σ ω j k ∧
        IsBest (rowsF J (seg ((a + b) / 2 + 1) b)) σ ω j k' ∧ IsBest (rowsF J (seg a ((a + b) / 2))) σ' ω' j k ∧
        IsBest (rowsF J (seg ((a + b) / 2 + 1) b)) σ' ω' j k' ∧
        (ω' k' + σ' k' j) - (ω' k + σ' k j) = (ω k' + σ k' j) - (ω k + σ k j) := fun j hj hN => by
      have g1 := (arg_win D true l a ((a + b) / 2) j hl (by omega) ((D.mono _ _ (by omega) (by omega)).trans hj) hN).best
      have g2 := (arg_win D true r ((a + b) / 2 + 1) b j hr hb hj hN).best
      refine ⟨_, _, g1, g2, best_congr D.mono hb hs hN (fun i hi => ⟨hi.1, by have := hi.2; omega⟩) g1,
        best_congr D.mono hb hs hN (fun i hi => ⟨by have := hi.1; omega, hi.2⟩) g2, ?_⟩
      have e1 := g1.1.1
      have e2 := g2.1.1
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show (arg true l a ((a + b) / 2) j).val ≤ (arg true r ((a + b) / 2 + 1) b j).val by
        have := e1.2; have := e2.1; omega)
      have := diff_eq D.mono hb hs hN e1.1 d (hd ▸ e2.2) (hd ▸ g2.1.2)
      rw [hd]; exact this
    refine ⟨hab, h1.congr fun j hj hN => ?_, h2.congr fun j hj hN => ?_,
      good_congr D l _ _ hl (by omega) fun i h3 h4 => hs i h3 (by omega), good_congr D r _ _ hr hb fun i h3 h4 => hs i (by omega) h4⟩
    · obtain ⟨k, k', g1, g2, g3, g4, e⟩ := key j hj hN
      rw [g1.maxAt_eq, g2.maxAt_eq, g3.maxAt_eq, g4.maxAt_eq]; omega
    · obtain ⟨k, k', g1, g2, g3, g4, e⟩ := key j hj hN
      rw [g1.maxAt_eq, g2.maxAt_eq, g3.maxAt_eq, g4.maxAt_eq]; omega

/-- **The repair**: if `S` contains all seams of the node, then the repaired tree is a switch tree for the new values. -/
theorem repair_good (D : Data m N J σ ω ev τ) (D' : Data m N J σ' ω' ev' τ') : ∀ (t : SwT) (a b : ℕ) (S : List ℕ), t.Good J N σ ω a b → b < m →
    (∀ i, a ≤ i → i < b → Seam J N σ σ' ω ω' i → i ∈ S) → (repair J N ev' t a b S).val.Good J N σ' ω' a b
  | .leaf, _, _, _, h, _, _ => h
  | .node s s' l r, a, b, S, h, hb, hs => by
    simp only [repair, val_bind, val_ite, val_pure]
    split_ifs with hS
    · refine good_congr D _ _ _ h hb fun i h1 h2 h3 => ?_
      have := hs i h1 h2 h3
      rw [List.isEmpty_iff.1 hS] at this
      exact absurd this List.not_mem_nil
    · obtain ⟨hab, -, -, hl, hr⟩ := h
      refine link_good D' (repair_good D D' l _ _ _ hl (by omega) fun i h1 h2 h3 => ?_)
        (repair_good D D' r _ _ _ hr hb fun i h1 h2 h3 => ?_) hab hb
      · exact List.mem_filter.2 ⟨hs i h1 (by omega) h3, by simpa using h2⟩
      · exact List.mem_filter.2 ⟨hs i (by omega) h2 h3, by simp only [decide_eq_true_eq]; omega⟩

end RangeLIS.PaperText.Switch
