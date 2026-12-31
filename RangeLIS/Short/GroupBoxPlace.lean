import RangeLIS.Short.GroupBoxProg

/-!
# Short proof: lem:group-boxes, lists and arrays for "Place"

`firstT_spec`: binary search; `upT_spec`; `fillT_spec`: after all writes a cell holds one of the numbers written into it, or nothing was written there; `nodup_fun`: answers along a list without repetition are a function.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps

theorem firstT_spec {p : ℕ → Bool} : ∀ (d a b : ℕ), a ≤ b → b - a < 2 ^ d → (∀ i j, i ≤ j → j < b → p i = true → p j = true) →
    (a ≤ (firstT p d a b).val ∧ (firstT p d a b).val ≤ b) ∧ (∀ i, a ≤ i → i < b → (p i = true ↔ (firstT p d a b).val ≤ i)) ∧ (firstT p d a b).cost ≤ d + 1
  | 0, a, b, h1, h2, _ => by
    simp only [firstT, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    exact ⟨⟨le_rfl, h1⟩, fun i _ _ => by simp at h2; omega, by omega⟩
  | d + 1, a, b, h1, h2, up => by
    simp only [firstT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    rw [pow_succ] at h2
    split_ifs with c e
    · exact ⟨⟨le_rfl, h1⟩, fun i _ _ => by omega, by omega⟩
    · obtain ⟨i1, i2, i3⟩ := firstT_spec (p := p) d a ((a + b) / 2) (by omega) (by omega) fun i j h h' => up i j h (by omega)
      refine ⟨⟨i1.1, by omega⟩, fun i h h' => ?_, by omega⟩
      rcases lt_or_ge i ((a + b) / 2) with k | k
      · exact i2 i h k
      · exact ⟨fun _ => i1.2.trans k, fun _ => up _ i k h' e⟩
    · obtain ⟨i1, i2, i3⟩ := firstT_spec (p := p) d ((a + b) / 2 + 1) b (by omega) (by omega) up
      refine ⟨⟨by omega, i1.2⟩, fun i h h' => ?_, by omega⟩
      rcases lt_or_ge ((a + b) / 2) i with k | k
      · exact i2 i k h'
      · exact ⟨fun hp => absurd (up i _ k (by omega) hp) e, fun _ => by omega⟩

theorem upT_spec : ∀ n a : ℕ, (upT n a).val = List.range' a n ∧ (upT n a).cost = n + 1
  | 0, a => by simp [upT]
  | n + 1, a => by
    obtain ⟨h1, h2⟩ := upT_spec n (a + 1)
    simp only [upT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1, h2, List.range'_succ]
    exact ⟨trivial, by omega⟩

theorem fillT_spec : ∀ (X : List (ℕ × Option ℤ)) (M : Array (Option (Option ℤ))), (fillT X M).cost = 2 * X.length + 1 ∧ (fillT X M).val.size = M.size ∧
    ∀ i < M.size, ((∀ x ∈ X, x.1 ≠ i) ∧ (fillT X M).val.getD i none = M.getD i none) ∨ ∃ x ∈ X, x.1 = i ∧ (fillT X M).val.getD i none = some x.2
  | [], M => by simp [fillT]
  | x :: X, M => by
    obtain ⟨h1, h2, h3⟩ := fillT_spec X (M.setIfInBounds x.1 (some x.2))
    simp only [fillT, val_bind, cost_bind, cost_tick, val_writeA, cost_writeA, h1, List.length_cons]
    refine ⟨by omega, by rw [h2, Array.size_setIfInBounds], fun i hi => ?_⟩
    rcases h3 i (by rwa [Array.size_setIfInBounds]) with ⟨k1, k2⟩ | ⟨y, hy, k1, k2⟩
    · by_cases e : x.1 = i
      · refine Or.inr ⟨x, List.mem_cons_self, e, ?_⟩
        rw [k2, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, if_pos e, if_pos (e ▸ hi)]; rfl
      · refine Or.inl ⟨fun y hy => ?_, ?_⟩
        · rcases List.mem_cons.1 hy with rfl | hy
          exacts [e, k1 y hy]
        · rw [k2, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, if_neg e, ← Array.getD_eq_getD_getElem?]
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, k1, k2⟩

/-- Answers along a list without repetition are a function. -/
theorem nodup_fun {β : Type} (d : β) : ∀ {J : List ℕ} {B : List β}, J.Nodup → J.length = B.length → ∃ g : ℕ → β, B = J.map g
  | [], [], _, _ => ⟨fun _ => d, rfl⟩
  | j :: J, b :: B, h, e => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    obtain ⟨g, hg⟩ := nodup_fun d h2 (by simpa using e)
    refine ⟨fun i => if i = j then b else g i, ?_⟩
    rw [List.map_cons, if_pos rfl, hg]
    congr 1
    exact List.map_congr_left fun i hi => by rw [if_neg]; rintro rfl; exact h1 hi

end RangeLIS.Short.Grp
