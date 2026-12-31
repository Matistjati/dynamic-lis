import RangeLIS.PaperText.CKernel

/-! # `lem:kernel`, `lem:cut-monge` -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube

/-- **`lem:kernel`** (§"Points and staircases"): "Let `Γ ≤ Γ'`. There is a permutation `π` of `{1,…,N}` such that
`K(s,t) = -Γ(s)₂ - (M - Γ'(t)₁) + #{ξ ≤ s : π(ξ) ≤ t}` for all `s,t`. If step `ξ` of `Γ` goes west through a position without a point, then step
`π(ξ)` of `Γ'` goes west through the same position. If step `ξ` goes north through a key without a point, then step `π(ξ)` goes north through
the same key." Difference: none. (`N = M + Y`; one `π` for all claims.) -/
theorem lem_kernel {M Y : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsPts M Y P) {Γ Γ' : ℕ → ℕ × ℕ} (hΓ : IsStair M Y Γ) (hΓ' : IsStair M Y Γ')
    (hle : StairLe M Y Γ Γ') : ∃ π : ℕ → ℕ, Set.BijOn π (Set.Icc 1 (M+Y)) (Set.Icc 1 (M+Y)) ∧
      (∀ s ≤ M+Y, ∀ t ≤ M+Y, ch P (Γ s) (Γ' t) = -((Γ s).2 : ℤ) - ((M : ℤ) - (Γ' t).1) + #{ξ ∈ Icc 1 s | π ξ ≤ t}) ∧
      (∀ ξ ∈ Icc 1 (M+Y), ∀ j, West Γ ξ j → (∀ c ∈ P, c.1 ≠ j) → West Γ' (π ξ) j) ∧
      (∀ ξ ∈ Icc 1 (M+Y), ∀ k, North Γ ξ k → (∀ c ∈ P, c.2 ≠ k) → North Γ' (π ξ) k) := by
  classical
  obtain ⟨η, hb, he⟩ := exists_column hP hΓ _ Γ' hΓ' hle rfl
  -- `K(s,0)`
  have h0 : ∀ s ≤ M + Y, ch P (Γ s) (Γ' 0) = -((Γ s).2 : ℤ) := fun s hs => by
    have := hΓ.diag s hs
    rw [hΓ'.first, ch_north (by simp) this.1]; simp
  have hsum : ∀ s ≤ M + Y, ∀ t ≤ M + Y, ch P (Γ s) (Γ' t) = -((Γ s).2 : ℤ) - ((M : ℤ) - (Γ' t).1) + #{τ ∈ Icc 1 t | η τ ≤ s} := by
    intro s hs t; induction t with
    | zero => intro _; rw [h0 s hs, hΓ'.first]; simp
    | succ t ih =>
      intro ht
      have h1 := he t ht s hs; have h2 := ih (by omega); have h3 := hΓ'.step t (by omega)
      have h4 : #{τ ∈ Icc 1 (t+1) | η τ ≤ s} = #{τ ∈ Icc 1 t | η τ ≤ s} + if η (t+1) ≤ s then 1 else 0 := by
        rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ t + 1), filter_insert]
        split_ifs
        · rw [card_insert_of_notMem (by simp)]
        · rfl
      rw [h4]; push_cast
      split_ifs at h1 ⊢ <;> omega
  -- the inverse permutation
  obtain ⟨π, hπ⟩ : ∃ π, Set.InvOn π η (Set.Icc 1 (M+Y)) (Set.Icc 1 (M+Y)) := ⟨_, hb.invOn_invFunOn⟩
  have hπb : Set.BijOn π (Set.Icc 1 (M+Y)) (Set.Icc 1 (M+Y)) := (Set.bijOn_comm hπ).2 hb
  have hK : ∀ s ≤ M+Y, ∀ t ≤ M+Y, ch P (Γ s) (Γ' t) = -((Γ s).2 : ℤ) - ((M : ℤ) - (Γ' t).1) + #{ξ ∈ Icc 1 s | π ξ ≤ t} := by
    intro s hs t ht
    rw [hsum s hs t ht]
    congr 2
    refine Finset.card_nbij' η π ?_ ?_ ?_ ?_ <;> intro x hx <;> simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hx ⊢
    · have hx' : x ∈ Set.Icc 1 (M+Y) := ⟨hx.1.1, by omega⟩
      have := hb.mapsTo hx'; rw [hπ.1 hx']; exact ⟨⟨this.1, hx.2⟩, hx.1.2⟩
    · have hx' : x ∈ Set.Icc 1 (M+Y) := ⟨hx.1.1, by omega⟩
      have := hπb.mapsTo hx'; rw [hπ.2 hx']; exact ⟨⟨this.1, hx.2⟩, hx.1.2⟩
    · exact hπ.1 ⟨hx.1.1, by omega⟩
    · exact hπ.2 ⟨hx.1.1, by omega⟩
  -- the difference of two neighbouring rows
  have hrow : ∀ ξ ∈ Icc 1 (M+Y), ∀ t ≤ M+Y, ch P (Γ ξ) (Γ' t) - ch P (Γ (ξ-1)) (Γ' t) =
      ((Γ (ξ-1)).2 : ℤ) - (Γ ξ).2 + if π ξ ≤ t then 1 else 0 := by
    intro ξ hξ t ht
    rw [mem_Icc] at hξ
    rw [hK ξ hξ.2 t ht, hK (ξ-1) (by omega) t ht]
    have h4 : #{x ∈ Icc 1 ξ | π x ≤ t} = #{x ∈ Icc 1 (ξ-1) | π x ≤ t} + if π ξ ≤ t then 1 else 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, ξ = k + 1 := ⟨ξ - 1, by omega⟩
      rw [Nat.add_sub_cancel, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ k + 1), filter_insert]
      split_ifs
      · rw [card_insert_of_notMem (by simp)]
      · rfl
    rw [h4]; push_cast; ring
  refine ⟨π, hπb, hK, fun ξ hξ j hw hj => ?_, fun ξ hξ k hw hk => ?_⟩
  · obtain ⟨w1, w2, w3⟩ := hw
    have hξ' := mem_Icc.1 hξ
    have hπξ := hπb.mapsTo (show ξ ∈ Set.Icc 1 (M+Y) from ⟨hξ'.1, hξ'.2⟩)
    have hv : ∀ t ≤ M+Y, π ξ ≤ t ↔ (Γ' t).1 < j := by
      intro t ht
      have h1 := hrow ξ hξ t ht
      rw [w3] at h1
      by_cases h2 : (Γ' t).1 < j
      · have h3 : (Γ (ξ-1)).2 ≤ (Γ' t).2 := by
          by_contra h3
          exact not_slt_of_le hΓ' hle (show ξ - 1 ≤ M + Y by omega) ht ⟨by omega, by omega⟩
        rw [ch_east (by omega) (by omega), ch_east (by omega) h3] at h1
        simp only [h2, iff_true]
        by_contra h4; rw [ite_eq_right h4] at h1; omega
      · have h3 : ch P (Γ ξ) (Γ' t) = ch P (Γ (ξ-1)) (Γ' t) := by
          by_cases h4 : (Γ (ξ-1)).2 ≤ (Γ' t).2
          · rw [ch_of_le ⟨by omega, by omega⟩, ch_of_le ⟨by omega, h4⟩]
            congr 2; ext c
            simp only [mem_box, SLt, w3]
            constructor
            · rintro ⟨a, ⟨b, d⟩, e⟩; have := hj c a; exact ⟨a, ⟨by omega, d⟩, e⟩
            · rintro ⟨a, ⟨b, d⟩, e⟩; exact ⟨a, ⟨by omega, d⟩, e⟩
          · rw [ch_north (by omega) (by omega), ch_north (by omega) (by omega), w3]
        simp only [h2, iff_false]
        intro h4; rw [ite_eq_left h4] at h1; omega
    have a1 := (hv (π ξ) hπξ.2).1 le_rfl
    have a2 : ¬ (Γ' (π ξ - 1)).1 < j := fun h => by
      have := (hv (π ξ - 1) (by have := hπξ.2; omega)).2 h; have := hπξ.1; omega
    have a3 := hΓ'.step (π ξ - 1) (by have := hπξ.1; have := hπξ.2; omega)
    rw [show π ξ - 1 + 1 = π ξ by have := hπξ.1; omega] at a3
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · obtain ⟨w1, w2, w3⟩ := hw
    have hξ' := mem_Icc.1 hξ
    have hπξ := hπb.mapsTo (show ξ ∈ Set.Icc 1 (M+Y) from ⟨hξ'.1, hξ'.2⟩)
    have hv : ∀ t ≤ M+Y, π ξ ≤ t ↔ k ≤ (Γ' t).2 := by
      intro t ht
      have h1 := hrow ξ hξ t ht
      by_cases h2 : k ≤ (Γ' t).2
      · have h3 : ch P (Γ ξ) (Γ' t) = ch P (Γ (ξ-1)) (Γ' t) := by
          by_cases h4 : (Γ ξ).1 ≤ (Γ' t).1
          · rw [ch_of_le ⟨h4, by omega⟩, ch_of_le ⟨by omega, by omega⟩]
            congr 2; ext c
            simp only [mem_box, SLt, w3]
            constructor
            · rintro ⟨a, ⟨b, d⟩, e⟩; exact ⟨a, ⟨b, by omega⟩, e⟩
            · rintro ⟨a, ⟨b, d⟩, e⟩; have := hk c a; exact ⟨a, ⟨b, by omega⟩, e⟩
          · rw [ch_east (by omega) (by omega), ch_east (by omega) (by omega), w3]
        simp only [h2, iff_true]
        by_contra h4; rw [ite_eq_right h4] at h1; omega
      · have h3 : (Γ ξ).1 ≤ (Γ' t).1 := by
          by_contra h3
          exact not_slt_of_le hΓ' hle hξ'.2 ht ⟨by omega, by omega⟩
        rw [ch_north (by omega) h3, ch_north (by omega) (by omega)] at h1
        simp only [h2, iff_false]
        intro h4; rw [ite_eq_left h4] at h1; omega
    have a1 := (hv (π ξ) hπξ.2).1 le_rfl
    have a2 : ¬ k ≤ (Γ' (π ξ - 1)).2 := fun h => by
      have := (hv (π ξ - 1) (by have := hπξ.2; omega)).2 h; have := hπξ.1; omega
    have a3 := hΓ'.step (π ξ - 1) (by have := hπξ.1; have := hπξ.2; omega)
    rw [show π ξ - 1 + 1 = π ξ by have := hπξ.1; omega] at a3
    refine ⟨?_, ?_, ?_⟩ <;> omega

namespace Cube

variable {M Y : ℕ}

/-- "Let `Γ` be the lowest staircase through `u` and `u'`": it goes through both, and what is under it and not on an axis is `≤ u` or `≤ u'`. -/
theorem exists_lowest {u u' : ℕ × ℕ} (hu : IsVtx M Y u) (hu' : IsVtx M Y u') (h1 : u'.1 ≤ u.1) (h2 : u.2 ≤ u'.2) :
    ∃ Γ, IsStair M Y Γ ∧ Γ (dg M u) = u ∧ Γ (dg M u') = u' ∧
      ∀ w, IsVtx M Y w → (Under M Γ w ↔ w ≤ u ∨ w ≤ u' ∨ w.1 = 0 ∨ w.2 = 0) := by
  obtain ⟨Γ, hΓ, hA⟩ := exists_stair (M := M) (Y := Y) (fun w => w ≤ u ∨ w ≤ u' ∨ w.1 = 0 ∨ w.2 = 0)
    (fun a b _ hab h => by
      have := hab.1; have := hab.2
      rcases h with h | h | h | h
      · exact Or.inl (hab.trans h)
      · exact Or.inr (Or.inl (hab.trans h))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega))))
    (fun a _ h => Or.inr (Or.inr h))
  refine ⟨Γ, hΓ, ?_, ?_, hA⟩
  · refine hΓ.on_of hu ((hA u hu).2 (Or.inl le_rfl)) fun h => ?_
    have h3 := h.1; have h4 := h.2
    rcases (hA _ (hΓ.vtx (dg_le hu))).1 (hΓ.under_self (dg_le hu)) with h5 | h5 | h5 | h5
    · have := h5.1; omega
    · have := h5.1; omega
    · omega
    · omega
  · refine hΓ.on_of hu' ((hA u' hu').2 (Or.inr (Or.inl le_rfl))) fun h => ?_
    have h3 := h.1; have h4 := h.2
    rcases (hA _ (hΓ.vtx (dg_le hu'))).1 (hΓ.under_self (dg_le hu')) with h5 | h5 | h5 | h5
    · have := h5.2; omega
    · have := h5.1; omega
    · omega
    · omega

/-- "… and `Γ'` the highest staircase through `v` and `v'`": what is under it is what does not exceed one of them in both coordinates. -/
theorem exists_highest {v v' : ℕ × ℕ} (hv : IsVtx M Y v) (hv' : IsVtx M Y v') (h1 : v'.1 ≤ v.1) (h2 : v.2 ≤ v'.2) :
    ∃ Γ, IsStair M Y Γ ∧ Γ (dg M v) = v ∧ Γ (dg M v') = v' ∧ ∀ w, IsVtx M Y w → (Under M Γ w ↔ ¬ SLt v w ∧ ¬ SLt v' w) := by
  obtain ⟨Γ, hΓ, hA⟩ := exists_stair (M := M) (Y := Y) (fun w => ¬ SLt v w ∧ ¬ SLt v' w)
    (fun a b _ hab h => ⟨fun h' => h.1 (h'.trans_le hab), fun h' => h.2 (h'.trans_le hab)⟩)
    (fun a _ h => ⟨fun h' => by have := h'.1; have := h'.2; omega, fun h' => by have := h'.1; have := h'.2; omega⟩)
  refine ⟨Γ, hΓ, ?_, ?_, hA⟩
  · exact hΓ.on_of hv ((hA v hv).2 ⟨SLt.irrefl v, fun h => by have := h.2; omega⟩)
      ((hA _ (hΓ.vtx (dg_le hv))).1 (hΓ.under_self (dg_le hv))).1
  · exact hΓ.on_of hv' ((hA v' hv').2 ⟨fun h => by have := h.1; omega, SLt.irrefl v'⟩)
      ((hA _ (hΓ.vtx (dg_le hv'))).1 (hΓ.under_self (dg_le hv'))).2

end Cube

/-- **`lem:cut-monge`** (§"Points and staircases"): "Let `u,u',v,v'` be vertices with `u'₁ ≤ u₁`, `u₂ ≤ u'₂`, `v'₁ ≤ v₁` and `v₂ ≤ v'₂`. If
`u' ≤ v` and `u ≤ v'`, then all four pairs are comparable, and `ch(u,v) + ch(u',v') ≥ ch(u,v') + ch(u',v)`." Difference: none. The proof is the one
of the text: lowest and highest staircase, then `lem:kernel`. -/
theorem lem_cut_monge {M Y : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsPts M Y P) {u u' v v' : ℕ × ℕ} (hu : IsVtx M Y u) (hu' : IsVtx M Y u')
    (hv : IsVtx M Y v) (hv' : IsVtx M Y v') (h1 : u'.1 ≤ u.1) (h2 : u.2 ≤ u'.2) (h3 : v'.1 ≤ v.1) (h4 : v.2 ≤ v'.2)
    (h5 : u' ≤ v) (h6 : u ≤ v') : (u ≤ v ∧ u ≤ v' ∧ u' ≤ v ∧ u' ≤ v') ∧ ch P u v' + ch P u' v ≤ ch P u v + ch P u' v' := by
  classical
  have a1 := h5.1; have a2 := h5.2; have a3 := h6.1; have a4 := h6.2
  refine ⟨⟨⟨by omega, by omega⟩, h6, h5, ⟨by omega, by omega⟩⟩, ?_⟩
  obtain ⟨Γ, hΓ, e1, e2, hA⟩ := exists_lowest hu hu' h1 h2
  obtain ⟨Γ', hΓ', e3, e4, hA'⟩ := exists_highest hv hv' h3 h4
  have hle : StairLe M Y Γ Γ' := fun s hs => by
    have h7 := (hA _ (hΓ.vtx hs)).1 (hΓ.under_self hs)
    have h8 : Under M Γ' (Γ s) := (hA' _ (hΓ.vtx hs)).2 <| by
      constructor <;> intro h <;> have b1 := h.1 <;> have b2 := h.2 <;>
        rcases h7 with h7 | h7 | h7 | h7 <;> first | omega | (have b3 := h7.1; have b4 := h7.2; omega)
    unfold Under at h8; rwa [hΓ.dg hs] at h8
  obtain ⟨π, -, hK, -⟩ := lem_kernel hP hΓ hΓ' hle
  have k1 := hK _ (dg_le hu) _ (dg_le hv); have k2 := hK _ (dg_le hu) _ (dg_le hv')
  have k3 := hK _ (dg_le hu') _ (dg_le hv); have k4 := hK _ (dg_le hu') _ (dg_le hv')
  rw [e1, e3] at k1; rw [e1, e4] at k2; rw [e2, e3] at k3; rw [e2, e4] at k4
  have hs : dg M u ≤ dg M u' := by unfold dg; omega
  have ht : dg M v ≤ dg M v' := by unfold dg; omega
  generalize dg M u = s at *; generalize dg M u' = s' at *; generalize dg M v = t at *; generalize dg M v' = t' at *
  -- "the left side minus the right side is the number of `ξ ∈ (s,s']` with `π(ξ) ∈ (t,t']`": here only `≥ 0`
  have hc : #{ξ ∈ Icc 1 s | π ξ ≤ t'} + #{ξ ∈ Icc 1 s' | π ξ ≤ t} ≤ #{ξ ∈ Icc 1 s | π ξ ≤ t} + #{ξ ∈ Icc 1 s' | π ξ ≤ t'} := by
    rw [← card_union_add_card_inter {ξ ∈ Icc 1 s | π ξ ≤ t'} {ξ ∈ Icc 1 s' | π ξ ≤ t}, add_comm (#{ξ ∈ Icc 1 s | π ξ ≤ t})]
    refine Nat.add_le_add (card_le_card fun ξ h => ?_) (card_le_card fun ξ h => ?_) <;>
      simp only [mem_union, mem_inter, mem_filter, mem_Icc] at h ⊢ <;> omega
  rw [k1, k2, k3, k4]; omega

end RangeLIS.PaperText
