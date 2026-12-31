import RangeLIS.Short.SweepItems

/-!
# Short proof: the items at an end or across a site

**Paper:** `lem:terms` ("each `x` is a site, and each `z` an end, of `≲ 1` terms"), used in `lem:sweep`: "`F^f_i(z)` is the largest result of the `≲ 1` terms that contain `z` as an end, and of all their layers"; "By lem:terms there are `≲ 1` such terms".

`tree_few`: a height lies in at most `D c` terms of a tree.  `numbers_spec`: the list of the items of these terms.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term
open RangeLIS.Curve.Low (TermOps Ver Block)
open Pass (Term Placed Tree)

variable {n m d ω : ℕ} {V : GView}

open Classical in
/-- **A height is in at most `D c` terms**, as a site or as an end. -/
theorem tree_few {τ : Type} [Fintype τ] {P : τ → Placed} {D c : ℕ} (H : Tree P D c) (z : ℤ) (S : Finset τ) (hS : ∀ t ∈ S, (P t).n₀ ≤ z ∧ z ≤ (P t).n₁) : S.card ≤ D * c := by
  have h1 : S ⊆ (Finset.range D).biUnion fun δ => S.filter fun t => (P t).d = δ := fun t ht => by
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]; exact ⟨_, H.depth t, ht, rfl⟩
  refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ c fun δ _ => ?_).trans (by rw [Finset.card_range]))
  rcases (S.filter fun t => (P t).d = δ).eq_empty_or_nonempty with h | ⟨s, hs⟩
  · rw [h]; simp
  · rw [Finset.mem_filter] at hs
    refine (Finset.card_le_card fun t ht => ?_).trans (H.few s)
    rw [Finset.mem_filter] at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have a := hS s hs.1; have b := hS t ht.1
    refine ⟨by omega, ?_⟩
    rcases H.disjoint t s (by omega) with h | h | h
    · exact h
    · omega
    · omega

/-- A list of terms that all contain the height `z` is short. -/
theorem names_few {P : {j // j ∈ V.all.val} → Placed} (H : Tree P ω ω) (z : ℤ) {L : List ℕ} (nd : L.Nodup) (hL : ∀ j ∈ L, ∃ h : j ∈ V.all.val, (P ⟨j, h⟩).n₀ ≤ z ∧ z ≤ (P ⟨j, h⟩).n₁) : L.length ≤ ω * ω := by
  classical
  rw [← List.toFinset_card_of_nodup nd]
  have := tree_few H z (Finset.univ.filter fun t : {j // j ∈ V.all.val} => t.1 ∈ L) fun t ht => by
    rw [Finset.mem_filter] at ht; exact (hL t.1 ht.2).2
  refine le_trans (Finset.card_le_card_of_surjOn (fun t : {j // j ∈ V.all.val} => t.1) fun j hj => ?_) this
  have hj : j ∈ L := by simpa using hj
  obtain ⟨h, -⟩ := hL j hj
  exact ⟨⟨j, h⟩, by simpa using hj, rfl⟩

/-- **The list of the items** of those terms of `L` that satisfy `p`. -/
theorem numbers_spec {L₀ : List ℕ} {A : Items} {s : ℕ → ℕ} (h : Numbered n m d V L₀ A s) (hω : ∀ j, (V.term j).cost ≤ ω) {ℓ : ℕ} (hℓ : ∀ j τ, (V.term j).val = some τ → (τ.items d).length ≤ ℓ) (p : Term → Bool) :
    ∀ (L : List ℕ), (∀ j ∈ L, j ∈ L₀) → L.Nodup → let r := numbersT n m V A.at_ p L
      r.val.Nodup ∧ (∀ k, k ∈ r.val ↔ ∃ j ∈ L, ∃ τ, (V.term j).val = some τ ∧ p τ.box = true ∧ ∃ q < (τ.items d).length, k = s j + q) ∧ r.val.length ≤ L.length * ℓ ∧ r.cost ≤ L.length * (ω + m + ℓ + 3) + 1
  | [], _, _ => by simp [numbersT]
  | j :: L, hL, nd => by
    have nd' := List.nodup_cons.1 nd
    obtain ⟨i1, i2, i3, i4⟩ := numbers_spec h hω hℓ p L (fun x hx => hL x (List.mem_cons_of_mem _ hx)) nd'.2
    have w := hω j
    have e1 : (L.length + 1) * ℓ = L.length * ℓ + ℓ := by ring
    have e2 : (L.length + 1) * (ω + m + ℓ + 3) = L.length * (ω + m + ℓ + 3) + (ω + m + ℓ + 3) := by ring
    intro r
    by_cases c : ∃ τ, (V.term j).val = some τ ∧ p τ.box = true
    · obtain ⟨τ, e, hp⟩ := c
      have f := h.find j (hL j List.mem_cons_self) τ e
      have g := Dic.getT_cost m (corner n τ.box) A.at_
      have lt := hℓ j τ e
      have rv : r.val = List.range' (s j) (τ.items d).length ++ (numbersT n m V A.at_ p L).val := by
        simp only [r, numbersT, val_bind, e, hp, if_true, f, Option.getD_some, val_appendL]
      have rc : r.cost = 1 + ((numbersT n m V A.at_ p L).cost + ((V.term j).cost + ((Dic.getT m (corner n τ.box) A.at_).cost + ((τ.items d).length + 1)))) := by
        simp only [r, numbersT, val_bind, cost_bind, e, hp, if_true, f, Option.getD_some, cost_appendL, List.length_range', cost_tick]
      have mem : ∀ k, k ∈ List.range' (s j) (τ.items d).length ↔ ∃ q < (τ.items d).length, k = s j + q := fun k => by
        rw [List.mem_range'_1]; exact ⟨fun a => ⟨k - s j, by omega, by omega⟩, fun ⟨q, a, b⟩ => by omega⟩
      refine ⟨?_, fun k => ?_, ?_, ?_⟩
      · rw [rv, List.nodup_append]
        refine ⟨List.nodup_range', i1, fun a ha b hb hab => ?_⟩
        obtain ⟨q, q1, q2⟩ := (mem a).1 ha
        obtain ⟨x, hx, σ, hσ, -, q', q3, q4⟩ := (i2 b).1 hb
        have := h.one j (hL j List.mem_cons_self) x (hL x (List.mem_cons_of_mem _ hx)) τ σ e hσ q q1 q' q3 (by omega)
        exact nd'.1 (this ▸ hx)
      · rw [rv, List.mem_append, mem, i2]
        constructor
        · rintro (⟨q, a, b⟩ | ⟨x, hx, r⟩)
          · exact ⟨j, List.mem_cons_self, τ, e, hp, q, a, b⟩
          · exact ⟨x, List.mem_cons_of_mem _ hx, r⟩
        · rintro ⟨x, hx, σ, hσ, r⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · obtain rfl : τ = σ := Option.some.inj (e.symm.trans hσ)
            exact Or.inl r.2
          · exact Or.inr ⟨x, hx, σ, hσ, r⟩
      · rw [rv, List.length_append, List.length_range', List.length_cons, e1]; omega
      · rw [rc, List.length_cons, e2]; omega
    · have rv : r.val = (numbersT n m V A.at_ p L).val ∧ r.cost = 1 + ((numbersT n m V A.at_ p L).cost + ((V.term j).cost + 0)) := by
        cases e : (V.term j).val with
        | none => constructor <;> simp only [r, numbersT, val_bind, cost_bind, e, val_pure, cost_pure, cost_tick]
        | some τ =>
          have hp : p τ.box ≠ true := fun hp => c ⟨τ, e, hp⟩
          constructor <;> simp only [r, numbersT, val_bind, cost_bind, e, if_neg hp, val_pure, cost_pure, cost_tick]
      refine ⟨by rw [rv.1]; exact i1, fun k => ?_, ?_, ?_⟩
      · rw [rv.1, i2]
        constructor
        · rintro ⟨x, hx, r⟩; exact ⟨x, List.mem_cons_of_mem _ hx, r⟩
        · rintro ⟨x, hx, σ, hσ, hp, r⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · exact absurd ⟨σ, hσ, hp⟩ c
          · exact ⟨x, hx, σ, hσ, hp, r⟩
      · rw [rv.1, List.length_cons, e1]; omega
      · rw [rv.2, List.length_cons, e2]; omega

end RangeLIS.Short
