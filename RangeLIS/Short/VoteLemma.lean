import RangeLIS.Short.VoteBoxes

/-!
# Short proof, §12.5: **`lem_group_boxes`** (lem:group-boxes)

**Paper:** `lem:group-boxes`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass

open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed)

variable {τ : Type} {Γ : τ → Type} [Fintype τ] [∀ t, Fintype (Γ t)] {H : GroupStep τ Γ} {High : τ → Prop}
variable {mF kT k D c e : ℕ} {M : ℕ → Mat} {A : ℕ → ℤ → ℤ → Prop} {con : Fin k → τ → Prop} {q : ℕ}

/-- **All layers of all marked high terms**, with lem:charge. -/
theorem votes_count (hq : ∀ t, Fintype.card (Γ t) ≤ q) (K : H.Ok High) (C : H.Changes High mF kT k D c e M A con) {L : List (Work τ Γ)} (g : ∀ w ∈ L, w.Good H High) (o : Ordered (L.map Work.B)) :
    ∑ t, ∑ γ, L.countP (fun w => by classical exact decide (w.kind = .high t ∧ (w.job t γ).isSome ∧ w.vote H t γ = none)) ≤
      ∑ t, ∑ γ, (flagsA L t γ + flagsC L t γ) + 12 * q * (e * k + 2 * c * D * mF) := by
  classical
  -- the names of each term
  have ex : ∀ t, ∃ ab : ℤ × ℤ, (∃ q ∈ L.map Work.B, Asks (H.P t).toTerm q) → NameHull (L.map Work.B) (H.P t).toTerm ab.1 ab.2 := fun t => by
    by_cases h : ∃ q ∈ L.map Work.B, Asks (H.P t).toTerm q
    · obtain ⟨a, b, N⟩ := exists_nameHull h
      exact ⟨(a, b), fun _ => N⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose ab hab using ex
  have ne : ∀ q ∈ L.map Work.B, q.r₁ ≤ q.r₂ ∧ q.c₁ ≤ q.c₂ := fun q hq => by obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hq; exact (g w hw).ne
  have ch := lem_charge C.tree o ne (lo := fun t => (ab t).1) (hi := fun t => (ab t).2) (m := mF) (A := A) (fun j hj => C.fam.boxed hj) (con := con) (e := e) C.few
  set X := Finset.univ.filter fun t => NameHull (L.map Work.B) (H.P t).toTerm (ab t).1 (ab t).2 with hX
  -- one term
  have one : ∀ t, ∑ γ, L.countP (fun w => decide (w.kind = .high t ∧ (w.job t γ).isSome ∧ w.vote H t γ = none)) ≤
      ∑ γ, (flagsA L t γ + flagsC L t γ) + if t ∈ X then 12 * q * charge mF con A H.P (fun t => (ab t).1) (fun t => (ab t).2) t else 0 := fun t => by
    by_cases s : ∃ w ∈ L, w.kind = .high t
    · have N := hab t (by obtain ⟨w, hw, hk⟩ := s; exact ⟨w.B, List.mem_map_of_mem hw, ((g w hw).setup K hk).ends⟩)
      rw [if_pos (by simpa [hX] using N)]
      calc _ ≤ ∑ γ, (flagsA L t γ + flagsC L t γ + 12 * charge mF con A H.P (fun t => (ab t).1) (fun t => (ab t).2) t) := Finset.sum_le_sum fun γ _ => vote_count K C g o γ N s
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
          refine Nat.add_le_add_left ((Nat.mul_le_mul_right _ (hq t)).trans (le_of_eq (by ring))) _
    · push Not at s
      refine (Finset.sum_eq_zero fun γ _ => List.countP_eq_zero.2 fun w hw => ?_).trans_le (Nat.zero_le _)
      simp [s w hw]
  calc _ ≤ ∑ t, (∑ γ, (flagsA L t γ + flagsC L t γ) + if t ∈ X then 12 * q * charge mF con A H.P (fun t => (ab t).1) (fun t => (ab t).2) t else 0) := Finset.sum_le_sum fun t _ => one t
    _ = ∑ t, ∑ γ, (flagsA L t γ + flagsC L t γ) + 12 * q * ∑ t ∈ X, charge mF con A H.P (fun t => (ab t).1) (fun t => (ab t).2) t := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ ch) _

/-- **lem:group-boxes (Boxes in one group)**, without the time.  "Let an ordered list of `ℓ` boxes `[i₁,i₂] × [z₁,z₂]` be given. Let the first and the last corner be solved, with the sites `x₁ ≤ x₂` and their reports, and let `ΔF^{f-1}` be equal to a known constant `ξ₁` on `[i₁,i₂] × [x₁,x₂]`. … one finds for all but `≲ k + Σ_c C_c` boxes a constant that is the value of `ΔF^f` on the whole box."

* `K`: the group at the two dates, both ordered; layers with ordered legs and offers `≤ T_f`; every pair of a marked high term is missed by at most `m = ηQ` layers at each of the two dates.
* `C`: what `k` events have changed.
* `g`: the numbers of each box are right; `L.map B` is the ordered list.
* `reporters`: for a box in a marked high term more than `3m` layers have reported at both corners (`lem_lost`, `lost_eighth`; the text: `¾Q`).
* `w.out H` is the result of the tests, with a vote of **more than `m`** layers.  With `mF ≤ 3k` and `kT ≤ k` the bound is the flags plus `(24 + 4e + 12Q(e + 6cD)) k`. -/
theorem lem_group_boxes (hq : ∀ t, Fintype.card (Γ t) ≤ q) (K : H.Ok High) (C : H.Changes High mF kT k D c e M A con) {L : List (Work τ Γ)} (g : ∀ w ∈ L, w.Good H High) (o : Ordered (L.map Work.B))
    (reporters : ∀ w ∈ L, ∀ t, w.kind = .high t → by classical exact 3 * (H.m t) < (Finset.univ.filter fun γ => (w.job t γ).isSome).card) :
    (∀ w ∈ L, ∀ ξ, w.out H = some ξ → ∀ i z, w.B.Has i z → H.G.val i z - H.Go.val i z = ξ) ∧
      L.countP (fun w => (w.out H).isNone) ≤ flagsT L + ∑ t, ∑ γ, (flagsA L t γ + flagsC L t γ) + (6 * (mF + kT) + 4 * (e * k) + 12 * q * (e * k + 2 * c * D * mF)) := by
  classical
  refine ⟨fun w hw ξ h => group_boxes_right K (g w hw) h, ?_⟩
  rcases L.eq_nil_or_concat with rfl | ⟨L', w₀, eL⟩
  · simp
  have hw₀ : w₀ ∈ L := by rw [eL]; simp
  have hi : H.G.i₀ ≤ H.G.i₁ := (g w₀ hw₀).names.1.trans ((g w₀ hw₀).ne.1.trans (g w₀ hw₀).names.2)
  obtain ⟨n, hn, ξ, -, m2⟩ := group_masks K C hi
  have card := marked_card C
  obtain ⟨p1, p2⟩ := place_count K g o
  have c1 := low_count K C hi g o
  have c2 := nonflat_shift m2 o (fun b hb => by obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hb; exact box_in (i₀ := H.G.i₀) (i₁ := H.G.i₁) (a := 0) (b := 0) (g w hw).ne (g w hw).names (g w hw).ends)
    (fun w => decide (w.d₁ ≠ w.d₂)) fun w hw h ⟨v, hv⟩ => by
      have h : w.d₁ ≠ w.d₂ := by simpa using h
      have h1 := hv _ _ ⟨⟨le_rfl, (g w hw).ne.1⟩, le_rfl, (g w hw).ne.2⟩
      have h2 := hv _ _ ⟨⟨(g w hw).ne.1, le_rfl⟩, (g w hw).ne.2, le_rfl⟩
      exact h (((g w hw).fst.trans h1).trans (h2.symm.trans (g w hw).lst.symm))
  have c3 := votes_count hq K C g o
  have c4 : L.countP (fun w => decide (∃ x : (Σ t, Γ t), w.kind = .high x.1 ∧ (w.job x.1 x.2).isSome ∧ w.vote H x.1 x.2 = none)) ≤ ∑ t, ∑ γ, L.countP (fun w => decide (w.kind = .high t ∧ (w.job t γ).isSome ∧ w.vote H t γ = none)) := by
    rw [← Fintype.sum_sigma']
    exact countP_le_sum L _ (fun x : (Σ t, Γ t) => fun w => decide (w.kind = .high x.1 ∧ (w.job x.1 x.2).isSome ∧ w.vote H x.1 x.2 = none)) fun w _ h => by simpa using h
  have s := countP_le_five L (fun w => (w.out H).isNone) (fun w => decide (∃ t, Part (Rect (H.P t).toTerm) ⟨w.x₁, w.x₂, w.B.c₁, w.B.c₂⟩)) (fun w => decide (w.kind = .low ∧ w.out H = none)) (fun w => decide (w.d₁ ≠ w.d₂))
    (fun w => decide (∃ x : (Σ t, Γ t), w.kind = .high x.1 ∧ (w.job x.1 x.2).isSome ∧ w.vote H x.1 x.2 = none)) (fun w => decide (∃ t, Part (fun x _ => (H.P t).toTerm.Site x) ⟨w.o₁, w.o₂, w.B.c₁, w.B.c₂⟩)) fun w hw h => by
      have h := Option.isNone_iff_eq_none.1 h
      simp only [decide_eq_true_eq]
      cases hk : w.kind with
      | cut => exact Or.inl ((g w hw).cut hk)
      | low => exact Or.inr (Or.inl ⟨rfl, h⟩)
      | high t =>
        rcases high_why K (g w hw) hk (reporters w hw t hk) h with q | ⟨γ, q⟩ | q
        · exact Or.inr (Or.inr (Or.inl q))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨t, γ⟩, rfl, q⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, q⟩)))
  omega

end RangeLIS.Short.Pass
