import RangeLIS.PaperText.CStaircases

/-! # §"Points and staircases": `lem:kernel` -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

variable {M Y : ℕ} {Γ Γ' : ℕ → ℕ × ℕ}

/-- The two claims about one unit square: `v' = v + (1,1)`, and `u` does not exceed `v` in both coordinates. If `v'` is a point, the score
grows by one; if not, it is the maximum of the scores to the two neighbours. -/
theorem ch_square {P : Finset (ℕ × ℕ)} (hP : IsPts M Y P) {u v : ℕ × ℕ} (huv : ¬ SLt v u) :
    ((v.1 + 1, v.2 + 1) ∈ P → ch P u (v.1 + 1, v.2 + 1) = ch P u v + 1) ∧
    ((v.1 + 1, v.2 + 1) ∉ P → ch P u (v.1 + 1, v.2 + 1) = max (ch P u (v.1 + 1, v.2)) (ch P u (v.1, v.2 + 1))) := by
  classical
  by_cases h : u ≤ v
  · have h1 := h.1; have h2 := h.2
    have hv' : u ≤ (v.1 + 1, v.2 + 1) := ⟨by dsimp; omega, by dsimp; omega⟩
    have hA : u ≤ (v.1 + 1, v.2) := ⟨by dsimp; omega, h2⟩
    have hC : u ≤ (v.1, v.2 + 1) := ⟨h1, by dsimp; omega⟩
    constructor
    · intro hp
      have e : box P u (v.1 + 1, v.2 + 1) = insert (v.1 + 1, v.2 + 1) (box P u v) := by
        ext c
        rw [mem_insert, mem_box, mem_box]
        constructor
        · rintro ⟨h3, h4, h5⟩
          by_cases hc : c = (v.1 + 1, v.2 + 1)
          · exact Or.inl hc
          · refine Or.inr ⟨h3, h4, ?_⟩
            have h6 : c.1 ≠ v.1 + 1 := fun e => hc (hP.inj_pos c h3 _ hp e)
            have h7 : c.2 ≠ v.2 + 1 := fun e => hc (hP.inj_key c h3 _ hp e)
            have := h5.1; have := h5.2
            exact ⟨by dsimp at *; omega, by dsimp at *; omega⟩
        · rintro (rfl | ⟨h3, h4, h5⟩)
          · exact ⟨hp, ⟨by dsimp; omega, by dsimp; omega⟩, le_rfl⟩
          · exact ⟨h3, h4, h5.trans ⟨by dsimp; omega, by dsimp; omega⟩⟩
      rw [ch_of_le hv', ch_of_le h, e]
      have h3 := len_insert_le (box P u v) (v.1 + 1, v.2 + 1)
      have h4 : len (box P u v) + len {(v.1 + 1, v.2 + 1)} ≤ len (box P u v ∪ {(v.1 + 1, v.2 + 1)}) := by
        refine len_add_le fun a ha b hb => ?_
        rw [mem_singleton] at hb; subst hb
        have := (mem_box.1 ha).2.2
        exact ⟨Nat.lt_succ_of_le this.1, Nat.lt_succ_of_le this.2⟩
      have h5 : 1 ≤ len {(v.1 + 1, v.2 + 1)} := by
        have : IsCh {(v.1 + 1, v.2 + 1)} := fun a ha b hb hab => absurd ((mem_singleton.1 ha).trans (mem_singleton.1 hb).symm) hab
        simpa using card_le_len this Subset.rfl
      rw [union_comm, ← insert_eq] at h4
      omega
    · intro hp
      apply le_antisymm
      · obtain ⟨B, hB, hc, hl⟩ := exists_len (box P u (v.1 + 1, v.2 + 1))
        rw [ch_of_le hv', ch_of_le hA, ch_of_le hC, ← hl]
        by_cases h3 : ∃ c ∈ B, c.1 = v.1 + 1
        · obtain ⟨c, hc1, hc2⟩ := h3
          have hc3 := mem_box.1 (hB hc1)
          have hc4 : c.2 ≤ v.2 := by
            have h5 := hc3.2.2.2; dsimp at h5
            by_contra h6
            have : c = (v.1 + 1, v.2 + 1) := Prod.ext hc2 (by dsimp; omega)
            exact hp (this ▸ hc3.1)
          refine le_max_of_le_left ?_
          have : #B ≤ len (box P u (v.1 + 1, v.2)) := card_le_len hc fun b hb => by
            have hb3 := mem_box.1 (hB hb)
            refine mem_box.2 ⟨hb3.1, hb3.2.1, hb3.2.2.1, ?_⟩
            by_cases e : b = c
            · rw [e]; exact hc4
            · rcases hc b hb c hc1 e with h5 | h5
              · exact h5.2.le.trans hc4
              · have := h5.1; have := hb3.2.2.1; dsimp at this; omega
          exact_mod_cast this
        · refine le_max_of_le_right ?_
          have : #B ≤ len (box P u (v.1, v.2 + 1)) := card_le_len hc fun b hb => by
            have hb3 := mem_box.1 (hB hb)
            refine mem_box.2 ⟨hb3.1, hb3.2.1, ?_, hb3.2.2.2⟩
            have h5 := hb3.2.2.1
            have h6 : b.1 ≠ v.1 + 1 := fun e => h3 ⟨b, hb, e⟩
            dsimp at h5 ⊢; omega
          exact_mod_cast this
      · rw [ch_of_le hv', ch_of_le hA, ch_of_le hC]
        refine max_le ?_ ?_ <;> norm_cast <;> refine len_mono fun c hc => ?_ <;> obtain ⟨h3, h4, h5⟩ := mem_box.1 hc <;>
          refine mem_box.2 ⟨h3, h4, h5.trans ⟨?_, ?_⟩⟩ <;> dsimp <;> omega
  · have h3 : ¬ (u.1 ≤ v.1 ∧ u.2 ≤ v.2) := h
    have h4 : ¬ (v.1 < u.1 ∧ v.2 < u.2) := huv
    by_cases h5 : v.1 < u.1
    · have h6 : u.2 ≤ v.2 := by omega
      have e1 := ch_east (P := P) (u := u) (v := v) h5.le h6
      have e2 := ch_east (P := P) (u := u) (v := (v.1 + 1, v.2 + 1)) h5 (by dsimp; omega)
      have e3 := ch_east (P := P) (u := u) (v := (v.1 + 1, v.2)) h5 h6
      have e4 := ch_east (P := P) (u := u) (v := (v.1, v.2 + 1)) h5.le (by dsimp; omega)
      rw [e1, e2, e3, e4]; dsimp; push_cast; omega
    · have h6 : v.2 < u.2 := by omega
      have e1 := ch_north (P := P) (u := u) (v := v) h6.le (by omega)
      have e2 := ch_north (P := P) (u := u) (v := (v.1 + 1, v.2 + 1)) h6 (by dsimp; omega)
      have e3 := ch_north (P := P) (u := u) (v := (v.1 + 1, v.2)) h6.le (by dsimp; omega)
      have e4 := ch_north (P := P) (u := u) (v := (v.1, v.2 + 1)) h6 (by dsimp; omega)
      rw [e1, e2, e3, e4]; dsimp; push_cast; omega

/-- "`u` does not exceed `v` in both coordinates, since it is under `Γ'`." -/
theorem not_slt_of_le (hΓ' : IsStair M Y Γ') (hle : StairLe M Y Γ Γ') {s t : ℕ} (hs : s ≤ M + Y) (ht : t ≤ M + Y) :
    ¬ SLt (Γ' t) (Γ s) := fun h => by
  have h1 := hle s hs; have h2 := h1.1; have h3 := h1.2
  have h4 := h.1; have h5 := h.2
  rcases le_total s t with h6 | h6
  · have := (hΓ'.mono h6 ht).2; omega
  · have := (hΓ'.mono h6 hs).1; omega

/-- Equation (column) of the proof: `η(t)` is the row from which on the column `t` gains. -/
def Column (M Y : ℕ) (P : Finset (ℕ × ℕ)) (Γ Γ' : ℕ → ℕ × ℕ) (η : ℕ → ℕ) : Prop :=
  Set.BijOn η (Set.Icc 1 (M+Y)) (Set.Icc 1 (M+Y)) ∧ ∀ t, t + 1 ≤ M + Y → ∀ s ≤ M + Y,
    ch P (Γ s) (Γ' (t+1)) - ch P (Γ s) (Γ' t) = (if η (t+1) ≤ s then 1 else 0) - (if (Γ' (t+1)).1 + 1 = (Γ' t).1 then 1 else 0)

/-- "If `Γ' = Γ`, … (column) holds with `η(t) = t`." -/
theorem column_self (P : Finset (ℕ × ℕ)) (hΓ : IsStair M Y Γ) : Column M Y P Γ Γ id := by
  refine ⟨Set.bijOn_id _, fun t ht s hs => ?_⟩
  have h1 := hΓ.step t (by omega)
  by_cases h : t + 1 ≤ s
  · have h2 := hΓ.mono h hs; have h3 := hΓ.mono (show t ≤ s by omega) hs
    rw [ch_north h2.2 h2.1, ch_north h3.2 h3.1]
    simp only [id, h, if_true]; split_ifs <;> omega
  · have h2 := hΓ.mono (show s ≤ t + 1 by omega) ht; have h3 := hΓ.mono (show s ≤ t by omega) (by omega)
    rw [ch_east h2.1 h2.2, ch_east h3.1 h3.2]
    simp only [id, h, if_false]; split_ifs <;> omega

/-- "We can go from `Γ` to `Γ'` through staircases by adding one unit square at a time": if `Γ ≤ Γ'` are different, `Γ'` has a corner that can
be replaced by the vertex one unit below. (The text takes squares away from the other end; the statement is the same.) -/
theorem exists_corner (hΓ : IsStair M Y Γ) (hΓ' : IsStair M Y Γ') (hle : StairLe M Y Γ Γ') (hne : ∃ s ≤ M + Y, Γ s ≠ Γ' s) :
    ∃ s, 1 ≤ s ∧ s + 1 ≤ M + Y ∧ Γ s ≠ Γ' s ∧ (Γ' s).1 = (Γ' (s-1)).1 ∧ (Γ' s).2 = (Γ' (s-1)).2 + 1 ∧
      (Γ' (s+1)).1 + 1 = (Γ' s).1 ∧ (Γ' (s+1)).2 = (Γ' s).2 := by
  classical
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image ((range (M+Y+1)).filter fun s => Γ s ≠ Γ' s) (fun s => (Γ' s).1 + (Γ' s).2)
    (by obtain ⟨s, h1, h2⟩ := hne; exact ⟨s, by simp [h2]; omega⟩)
  simp only [mem_filter, mem_range] at hs hmax
  obtain ⟨hs1, hs2⟩ := hs
  have hs0 : s ≠ 0 := fun e => hs2 (by rw [e, hΓ.first, hΓ'.first])
  have hsN : s ≠ M + Y := fun e => hs2 (by rw [e, hΓ.last, hΓ'.last])
  have d1 := hΓ.diag s (by omega); have d2 := hΓ'.diag s (by omega)
  have l := hle s (by omega); have l1 := l.1
  have l2 : (Γ s).1 < (Γ' s).1 := lt_of_le_of_ne l1 fun e => hs2 (Prod.ext e (by omega))
  refine ⟨s, by omega, by omega, hs2, ?_⟩
  have st1 := hΓ'.step (s-1) (by omega); have st2 := hΓ'.step s (by omega)
  have gt1 := hΓ.step (s-1) (by omega); have gt2 := hΓ.step s (by omega)
  rw [show s - 1 + 1 = s by omega] at st1 gt1
  have a1 : (Γ' s).1 = (Γ' (s-1)).1 ∧ (Γ' s).2 = (Γ' (s-1)).2 + 1 := by
    rcases st1 with h | h
    · exfalso
      have : Γ (s-1) = Γ' (s-1) := by
        by_contra h3; have := hmax (s-1) ⟨by omega, h3⟩; clear gt1 gt2 st2; omega
      rw [this] at gt1; clear gt2 st2 hmax; rcases gt1 with h' | h' <;> omega
    · exact h
  have a2 : (Γ' (s+1)).1 + 1 = (Γ' s).1 ∧ (Γ' (s+1)).2 = (Γ' s).2 := by
    rcases st2 with h | h
    · exact h
    · exfalso
      have : Γ (s+1) = Γ' (s+1) := by
        by_contra h3; have := hmax (s+1) ⟨by omega, h3⟩; clear gt1 gt2 st1; omega
      rw [this] at gt2; clear gt1 st1 hmax; rcases gt2 with h' | h' <;> omega
  exact ⟨a1.1, a1.2, a2.1, a2.2⟩

/-- The step of the induction: (column) for the staircase below gives (column) for the one with the square. -/
theorem column_step {P : Finset (ℕ × ℕ)} (hP : IsPts M Y P) {Γ₀ : ℕ → ℕ × ℕ} (h0 : IsStair M Y Γ₀) (hle : StairLe M Y Γ Γ₀)
    {t : ℕ} (ht : 1 ≤ t) (ht' : t + 1 ≤ M + Y) (hw : (Γ₀ t).1 + 1 = (Γ₀ (t-1)).1 ∧ (Γ₀ t).2 = (Γ₀ (t-1)).2)
    (hn : (Γ₀ (t+1)).1 = (Γ₀ t).1 ∧ (Γ₀ (t+1)).2 = (Γ₀ t).2 + 1)
    (hΓ' : Γ' = Function.update Γ₀ t ((Γ₀ t).1 + 1, (Γ₀ t).2 + 1)) (h : ∃ η, Column M Y P Γ Γ₀ η) : ∃ η, Column M Y P Γ Γ' η := by
  classical
  obtain ⟨η, hb, he⟩ := h
  have e1 : Γ' t = ((Γ₀ t).1 + 1, (Γ₀ t).2 + 1) := by rw [hΓ', Function.update_self]
  have e2 : ∀ s, s ≠ t → Γ' s = Γ₀ s := fun s hs => by rw [hΓ', Function.update_of_ne hs]
  have eA : ((Γ₀ t).1 + 1, (Γ₀ t).2) = Γ₀ (t-1) := Prod.ext hw.1 hw.2
  have eC : ((Γ₀ t).1, (Γ₀ t).2 + 1) = Γ₀ (t+1) := Prod.ext hn.1.symm hn.2.symm
  have old : ∀ i, i + 1 ≤ M + Y → i ≠ t → i + 1 ≠ t → ∀ s ≤ M + Y, ch P (Γ s) (Γ' (i+1)) - ch P (Γ s) (Γ' i) =
      (if η (i+1) ≤ s then 1 else 0) - (if (Γ' (i+1)).1 + 1 = (Γ' i).1 then 1 else 0) := fun i hi h1 h2 s hs => by
    rw [e2 _ h1, e2 _ h2]; exact he i hi s hs
  have hA : ∀ s ≤ M + Y, ch P (Γ s) (Γ₀ (t-1)) - ch P (Γ s) (Γ₀ t) = 1 - (if η t ≤ s then 1 else 0) := fun s hs => by
    have := he (t-1) (by omega) s hs
    rw [show t - 1 + 1 = t by omega, if_pos hw.1] at this; omega
  have hC : ∀ s ≤ M + Y, ch P (Γ s) (Γ₀ (t+1)) - ch P (Γ s) (Γ₀ t) = if η (t+1) ≤ s then 1 else 0 := fun s hs => by
    have := he t ht' s hs
    rw [if_neg (by omega : ¬ (Γ₀ (t+1)).1 + 1 = (Γ₀ t).1)] at this; omega
  have n1 : ¬ (Γ' t).1 + 1 = (Γ' (t-1)).1 := by rw [e1, e2 _ (by omega)]; dsimp; omega
  have n2 : (Γ' (t+1)).1 + 1 = (Γ' t).1 := by rw [e1, e2 _ (by omega)]; dsimp; omega
  -- it is enough to give the two new values
  have fin : ∀ η', Set.BijOn η' (Set.Icc 1 (M+Y)) (Set.Icc 1 (M+Y)) → (∀ i, i ≠ t → i ≠ t + 1 → η' i = η i) →
      (∀ s ≤ M + Y, ch P (Γ s) (Γ' t) - ch P (Γ s) (Γ₀ (t-1)) = if η' t ≤ s then 1 else 0) →
      (∀ s ≤ M + Y, ch P (Γ s) (Γ₀ (t+1)) - ch P (Γ s) (Γ' t) = (if η' (t+1) ≤ s then 1 else 0) - 1) → Column M Y P Γ Γ' η' := by
    refine fun η' h1 h2 h3 h4 => ⟨h1, fun i hi s hs => ?_⟩
    by_cases i1 : i = t
    · subst i1; rw [if_pos n2, e2 (i+1) (by omega)]; exact h4 s hs
    · by_cases i2 : i + 1 = t
      · subst i2
        have := h3 s hs
        rw [show i + 1 - 1 = i by omega] at this n1
        rw [if_neg n1, e2 i i1]; omega
      · rw [old i hi i1 i2 s hs, h2 _ i2 (by omega)]
  by_cases hp : ((Γ₀ t).1 + 1, (Γ₀ t).2 + 1) ∈ P
  · refine ⟨η, fin η hb (fun _ _ _ => rfl) (fun s hs => ?_) fun s hs => ?_⟩ <;>
      have h1 := (ch_square hP (not_slt_of_le h0 hle hs (show t ≤ M + Y by omega))).1 hp <;>
      have h2 := hA s hs <;> have h3 := hC s hs <;> rw [e1, h1] <;> omega
  · by_cases hm : η t ≤ η (t+1)
    · refine ⟨η ∘ Equiv.swap t (t+1), fin _ (hb.comp ?_) (fun i i1 i2 => by simp [Equiv.swap_apply_of_ne_of_ne i1 i2]) (fun s hs => ?_) fun s hs => ?_⟩
      · refine ⟨fun x hx => ?_, (Equiv.injective _).injOn, fun x hx => ⟨Equiv.swap t (t+1) x, ?_, by simp⟩⟩ <;>
          simp only [Set.mem_Icc] at hx ⊢ <;> rw [Equiv.swap_apply_def] <;> split_ifs <;> omega
      all_goals
        have h1 := (ch_square hP (not_slt_of_le h0 hle hs (show t ≤ M + Y by omega))).2 hp
        have h2 := hA s hs
        have h3 := hC s hs
        rw [eA, eC] at h1
        rw [e1, h1]
        simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]
        split_ifs at h2 h3 ⊢ <;> omega
    · refine ⟨η, fin η hb (fun _ _ _ => rfl) (fun s hs => ?_) fun s hs => ?_⟩ <;>
        have h1 := (ch_square hP (not_slt_of_le h0 hle hs (show t ≤ M + Y by omega))).2 hp <;>
        have h2 := hA s hs <;> have h3 := hC s hs <;> rw [eA, eC] at h1 <;> rw [e1, h1] <;> split_ifs at h2 h3 ⊢ <;> omega

/-- "The claim is that for every `t ≥ 1` there is a number `η(t)` such that (column), and that `η` is a permutation." -/
theorem exists_column {P : Finset (ℕ × ℕ)} (hP : IsPts M Y P) (hΓ : IsStair M Y Γ) :
    ∀ n, ∀ Γ', IsStair M Y Γ' → StairLe M Y Γ Γ' → ∑ s ∈ range (M+Y+1), (Γ' s).1 = n → ∃ η, Column M Y P Γ Γ' η := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Γ' hΓ' hle hsum
    by_cases hne : ∃ s ≤ M + Y, Γ s ≠ Γ' s
    · obtain ⟨t, ht, ht', h1, h2, h3, h4, h5⟩ := exists_corner hΓ hΓ' hle hne
      have d1 := hΓ.diag t (by omega); have d2 := hΓ'.diag t (by omega)
      have l := hle t (by omega); have l1 := l.1
      have l2 : (Γ t).1 < (Γ' t).1 := lt_of_le_of_ne l1 fun e => h1 (Prod.ext e (by omega))
      set Γ₀ := Function.update Γ' t ((Γ' t).1 - 1, (Γ' t).2 - 1) with hG
      have e1 : Γ₀ t = ((Γ' t).1 - 1, (Γ' t).2 - 1) := by rw [hG, Function.update_self]
      have e2 : ∀ s, s ≠ t → Γ₀ s = Γ' s := fun s hs => by rw [hG, Function.update_of_ne hs]
      have hs0 : IsStair M Y Γ₀ := by
        refine ⟨by rw [e2 _ (by omega), hΓ'.first], by rw [e2 _ (by omega), hΓ'.last], fun s hs => ?_⟩
        by_cases i1 : s = t
        · subst i1; rw [e1, e2 _ (by omega)]; dsimp; omega
        · by_cases i2 : s + 1 = t
          · subst i2; rw [e1, e2 _ i1]; rw [show s + 1 - 1 = s by omega] at h2 h3; dsimp; omega
          · rw [e2 _ i1, e2 _ i2]; exact hΓ'.step s hs
      have hle0 : StairLe M Y Γ Γ₀ := fun s hs => by
        by_cases i1 : s = t
        · subst i1; rw [e1]; exact ⟨by dsimp; omega, by dsimp; omega⟩
        · rw [e2 _ i1]; exact hle s hs
      have hlt : ∑ s ∈ range (M+Y+1), (Γ₀ s).1 < n := by
        rw [← hsum]
        refine Finset.sum_lt_sum (fun s _ => ?_) ⟨t, by simp; omega, by rw [e1]; dsimp; omega⟩
        by_cases i1 : s = t
        · subst i1; rw [e1]; dsimp; omega
        · rw [e2 _ i1]
      refine column_step hP hs0 hle0 ht ht' ?_ ?_ ?_ (ih _ hlt Γ₀ hs0 hle0 rfl)
      · rw [e1, e2 _ (by omega)]; dsimp; omega
      · rw [e1, e2 _ (by omega)]; dsimp; omega
      · rw [e1, hG, Function.update_idem]
        have : ((Γ' t).1 - 1 + 1, (Γ' t).2 - 1 + 1) = Γ' t := Prod.ext (by dsimp; omega) (by dsimp; omega)
        dsimp only
        rw [this, Function.update_eq_self]
    · push Not at hne
      refine ⟨id, (column_self P hΓ).1, fun t ht s hs => ?_⟩
      rw [← hne _ ht, ← hne t (by omega)]
      exact (column_self P hΓ).2 t ht s hs

end RangeLIS.PaperText.Cube
