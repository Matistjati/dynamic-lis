import RangeLIS.PaperText.DSelCorner

/-!
# "The staircases have `O(m+r)` turns in total" (Section "Strips")

A turn is a vertex where the direction changes: `WN` from west to north, `NW` from north to west.
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y r : ℕ} {p : Fin r → Pair} {P₀ : Finset Pair} {S g ν : ℕ} {Γ : ℕ → Staircase M Y}

namespace Legs

/-- Step `s` goes west (for `1 ≤ s ≤ M+Y`). -/
def west (G : Staircase M Y) (s : ℕ) : Prop := G s = ((G (s - 1)).1 - 1, (G (s - 1)).2)

/-- The turns from west to north. -/
noncomputable def WN (G : Staircase M Y) : Finset ℕ := by
  classical exact (Finset.Ico 1 (M + Y)).filter fun s => west G s ∧ ¬ west G (s + 1)
/-- The turns from north to west. -/
noncomputable def NW (G : Staircase M Y) : Finset ℕ := by
  classical exact (Finset.Ico 1 (M + Y)).filter fun s => ¬ west G s ∧ west G (s + 1)
/-- The number of turns. -/
noncomputable def turns (G : Staircase M Y) : ℕ := (WN G).card + (NW G).card

/-- The two kinds of turns alternate. -/
theorem turns_alternate (G : Staircase M Y) : (WN G).card ≤ (NW G).card + 1 ∧ (NW G).card ≤ (WN G).card + 1 := by
  classical
  have key : ∀ n, (((Finset.Ico 1 (n + 1)).filter fun s => ¬ west G s ∧ west G (s + 1)).card : ℤ) -
      ((Finset.Ico 1 (n + 1)).filter fun s => west G s ∧ ¬ west G (s + 1)).card =
      (if west G (n + 1) then 1 else 0) - if west G 1 then 1 else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hI : Finset.Ico 1 (n + 1 + 1) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hn : n + 1 ∉ Finset.Ico 1 (n + 1) := by simp
      rw [hI, Finset.filter_insert, Finset.filter_insert]
      by_cases h1 : west G (n + 1) <;> by_cases h2 : west G (n + 1 + 1) <;>
        simp only [h1, h2, not_true, not_false_iff, and_true, and_false, true_and, false_and, ↓reduceIte] at ih ⊢ <;>
        (try rw [Finset.card_insert_of_notMem fun h => hn (Finset.mem_filter.mp h).1]) <;> push_cast <;> omega
  unfold WN NW
  rcases Nat.eq_zero_or_pos (M + Y) with h0 | h0
  · rw [h0]; simp
  · obtain ⟨n, hn⟩ : ∃ n, M + Y = n + 1 := ⟨M + Y - 1, by omega⟩
    rw [hn]
    have := key n
    split_ifs at this <;> omega

theorem west_or (G : Staircase M Y) {s : ℕ} (h1 : 1 ≤ s) (h2 : s ≤ M + Y) :
    west G s ∨ G s = ((G (s - 1)).1, (G (s - 1)).2 + 1) := by
  have := G.step (s - 1) (by omega)
  rwa [Nat.sub_add_cancel h1] at this

/-- `Γ_ν`, `0 < ν < g`: a turn from west to north at `u` belongs to the point `u+(1,1)`, which has side rank `νS+1`. -/
theorem turns_mid (h₀ : PointSet M Y P₀) (hΓ : LayerStairs p P₀ S g Γ) (h1 : 0 < ν) (h2 : ν < g) :
    turns (Γ ν) ≤ 2 * ((rel p P₀).filter fun c => rankIn (rel p P₀) c = ν * S + 1).card + 1 := by
  have hWN : (WN (Γ ν)).card ≤ ((rel p P₀).filter fun c => rankIn (rel p P₀) c = ν * S + 1).card := by
    refine Finset.card_le_card_of_injOn (fun s => ((Γ ν s).1 + 1, (Γ ν s).2 + 1)) (fun s hs => ?_) ?_
    · unfold WN at hs
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Ico] at hs
      obtain ⟨⟨s1, s2⟩, hw, hn⟩ := hs
      have hn' := (west_or (Γ ν) (show 1 ≤ s + 1 by omega) (by omega)).resolve_left hn
      rw [Nat.add_sub_cancel] at hn'
      have v0 := (Γ ν).vert (show s - 1 ≤ M + Y by omega)
      have v1 := (Γ ν).vert (show s ≤ M + Y by omega)
      have v2 := (Γ ν).vert (show s + 1 ≤ M + Y by omega)
      have e0 : (Γ ν s).1 = (Γ ν (s - 1)).1 - 1 := by have := congrArg Prod.fst hw; exact this
      have e0' : (Γ ν s).2 = (Γ ν (s - 1)).2 := by have := congrArg Prod.snd hw; exact this
      have e2 : (Γ ν (s + 1)).2 = (Γ ν s).2 + 1 := by rw [hn']
      have e2' : (Γ ν (s + 1)).1 = (Γ ν s).1 := by rw [hn']
      have hv : IsVertex M Y ((Γ ν s).1 + 1, (Γ ν s).2 + 1) := by
        obtain ⟨a1, a2, a3, a4⟩ := v0; obtain ⟨b1, b2, b3, b4⟩ := v1; obtain ⟨c1, c2, c3, c4⟩ := v2
        exact ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩
      have hpast : ¬ Under (Γ ν) ((Γ ν s).1 + 1, (Γ ν s).2 + 1) :=
        past_of_slt (show s ≤ M + Y by omega) ⟨by simp only; omega, by simp only; omega⟩
      rw [under_mid h₀ hΓ h1 h2 hv] at hpast
      push Not at hpast
      obtain ⟨c, hc, hrank, hle⟩ := hpast
      have n1 := (under_mid h₀ hΓ h1 h2 v0).mp ⟨s - 1, by omega, le_rfl⟩ c hc hrank
      have n2 := (under_mid h₀ hΓ h1 h2 v2).mp ⟨s + 1, by omega, le_rfl⟩ c hc hrank
      have l1 := hle.1; have l2 := hle.2
      simp only at l1 l2
      have k1 : c.2 = (Γ ν s).2 + 1 := by by_contra h; exact n1 ⟨by omega, by omega⟩
      have k2 : c.1 = (Γ ν s).1 + 1 := by by_contra h; exact n2 ⟨by omega, by omega⟩
      have hce : c = ((Γ ν s).1 + 1, (Γ ν s).2 + 1) := Prod.ext k2 k1
      simp only [Finset.coe_filter, Set.mem_setOf_eq]
      rw [← hce]; exact ⟨hc, hrank⟩
    · intro s hs s' hs' e
      unfold WN at hs hs'
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Ico] at hs hs'
      have d := (Γ ν).diag (show s ≤ M + Y by omega); have d' := (Γ ν).diag (show s' ≤ M + Y by omega)
      have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
      simp only at e1 e2; omega
  have := (turns_alternate (Γ ν)).2
  unfold turns; omega

/-- `Γ₀`: a turn from north to west is a pivot. -/
theorem turns_zero (hp : Pivots M Y p) (hΓ : LayerStairs p P₀ S g Γ) : turns (Γ 0) ≤ 2 * r + 1 := by
  classical
  have hNW : (NW (Γ 0)).card ≤ r := by
    have : NW (Γ 0) ⊆ (Finset.univ : Finset (Fin r)).image fun i => dg M (p i) := by
      intro s hs
      unfold NW at hs
      simp only [Finset.mem_filter, Finset.mem_Ico] at hs
      obtain ⟨⟨s1, s2⟩, hn, hw⟩ := hs
      have hn' := (west_or (Γ 0) s1 (by omega)).resolve_left hn
      unfold west at hw
      rw [Nat.add_sub_cancel] at hw
      have v0 := (Γ 0).vert (show s - 1 ≤ M + Y by omega)
      have v1 := (Γ 0).vert (show s ≤ M + Y by omega)
      have v2 := (Γ 0).vert (show s + 1 ≤ M + Y by omega)
      have e2 : (Γ 0 s).2 = (Γ 0 (s - 1)).2 + 1 := by have := congrArg Prod.snd hn'; exact this
      have e1 : (Γ 0 (s + 1)).1 = (Γ 0 s).1 - 1 := by have := congrArg Prod.fst hw; exact this
      rcases (under_zero hp hΓ v1).mp ⟨s, by omega, le_rfl⟩ with h | h | ⟨i, h⟩
      · have := v2.1; omega
      · have := v0.2.2.1; omega
      · refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
        obtain ⟨t, ht, e⟩ := hΓ.low_on i
        have hst : t = s := by
          rcases lt_trichotomy t s with hl | hl | hl
          · have := ((Γ 0).nw (show t ≤ s - 1 by omega) (by omega)).2
            have := h.2; rw [← e] at this; omega
          · exact hl
          · have := ((Γ 0).nw (show s + 1 ≤ t by omega) ht).1
            have := h.1; rw [← e] at this; omega
        rw [← e, hst]
        have d := (Γ 0).diag (show s ≤ M + Y by omega)
        unfold dg; omega
    refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
    simp
  have := (turns_alternate (Γ 0)).1
  unfold turns; omega

/-- `Γ_g` has at most one turn. -/
theorem turns_top (hΓ : LayerStairs p P₀ S g Γ) : turns (Γ g) ≤ 1 := by
  have hWN : (WN (Γ g)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs
    unfold WN at hs
    simp only [Finset.mem_filter, Finset.mem_Ico] at hs
    obtain ⟨⟨s1, s2⟩, hw, hn⟩ := hs
    have hn' := (west_or (Γ g) (show 1 ≤ s + 1 by omega) (by omega)).resolve_left hn
    rw [Nat.add_sub_cancel] at hn'
    have v0 := (Γ g).vert (show s - 1 ≤ M + Y by omega)
    have v1 := (Γ g).vert (show s ≤ M + Y by omega)
    have v2 := (Γ g).vert (show s + 1 ≤ M + Y by omega)
    have e0 : (Γ g s).1 = (Γ g (s - 1)).1 - 1 := by have := congrArg Prod.fst hw; exact this
    have e2 : (Γ g (s + 1)).2 = (Γ g s).2 + 1 := by have := congrArg Prod.snd hn'; exact this
    have hv : IsVertex M Y ((Γ g s).1 + 1, (Γ g s).2 + 1) := by
      obtain ⟨a1, a2, a3, a4⟩ := v0; obtain ⟨b1, b2, b3, b4⟩ := v1; obtain ⟨c1, c2, c3, c4⟩ := v2
      exact ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩
    exact past_of_slt (show s ≤ M + Y by omega) (show Γ g s ≺ _ from ⟨by simp only; omega, by simp only; omega⟩)
      (under_top hΓ hv)
  have := (turns_alternate (Γ g)).2
  unfold turns; omega

end Legs

/-- "The staircases have `O(m+r)` turns in total": with `m` points at the build and `g ≤ m+1` strips there are at most
`3m+2r+3` turns. -/
theorem stairs_turns (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hS : 1 ≤ S) (hΓ : LayerStairs p P₀ S g Γ)
    (hg : g ≤ P₀.card + 1) : ∑ ν ∈ Finset.range (g + 1), turns (Γ ν) ≤ 3 * P₀.card + 2 * r + 3 := by
  classical
  have g1 : 1 ≤ g := by rw [hΓ.g_eq]; exact le_max_left _ _
  have mid : ∀ n, n + 1 ≤ g → ∑ ν ∈ Finset.Ico 1 (n + 1), turns (Γ ν) ≤
      2 * ((rel p P₀).filter fun c => rankIn (rel p P₀) c ≤ n * S + 1).card + n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_Ico_succ_top (by omega)]
      have h1 := ih (by omega)
      have h2 := turns_mid h₀ hΓ (show 0 < n + 1 by omega) (by omega)
      have h3 : ((rel p P₀).filter fun c => rankIn (rel p P₀) c ≤ n * S + 1).card +
          ((rel p P₀).filter fun c => rankIn (rel p P₀) c = (n + 1) * S + 1).card ≤
          ((rel p P₀).filter fun c => rankIn (rel p P₀) c ≤ (n + 1) * S + 1).card := by
        have e : (n + 1) * S = n * S + S := by ring
        rw [← Finset.card_union_of_disjoint]
        · refine Finset.card_le_card fun x hx => ?_
          simp only [Finset.mem_union, Finset.mem_filter] at hx ⊢
          rcases hx with h | h
          · exact ⟨h.1, by omega⟩
          · exact ⟨h.1, h.2.le⟩
        · rw [Finset.disjoint_filter]; intro x _ h h'; omega
      omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' g1
  have h1 := mid n le_rfl
  have h2 := turns_zero hp hΓ
  have h3 := turns_top hΓ
  have h4 : ((rel p P₀).filter fun c => rankIn (rel p P₀) c ≤ n * S + 1).card ≤ P₀.card :=
    Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [zero_add] at *
  omega

end RangeLIS.PaperText
