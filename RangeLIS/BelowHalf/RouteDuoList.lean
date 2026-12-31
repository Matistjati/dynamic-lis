module

public import RangeLIS.BelowHalf.RouteDuoDefs
public import RangeLIS.BelowHalf.RouteGood

/-!
# Marks on two levels: the two programs on lists

* **`every_spec`**: a sublist; its length times `h` is at most the length; between two bounds without a chosen element there are fewer than `h` elements.
* **`takeIn_spec`**: the marks of one piece of a row, in one pass through all marks.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS

theorem everyFrom_spec (s : ℕ) : ∀ (xs : List ℤ) (k : ℕ), k ≤ s → let r := everyFrom s k xs
    r.val.Sublist xs ∧ (s + 1) * r.val.length + k ≤ xs.length + s ∧ r.cost = xs.length + 1 ∧
      ∀ a b : ℤ, xs.Pairwise (· < ·) → (∀ y ∈ r.val, ¬ (a < y ∧ y < b)) → (xs.filter fun x => decide (a < x ∧ x < b)).length ≤ s ∧
        ((∀ x ∈ xs, a < x) → (xs.filter fun x => decide (a < x ∧ x < b)).length ≤ k)
  | [], k, hk => by simp [everyFrom, hk]
  | x :: xs, 0, _ => by
    obtain ⟨a1, a2, a3, a4⟩ := everyFrom_spec s xs s le_rfl
    simp only [everyFrom, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons]
    refine ⟨a1.cons₂ x, by rw [Nat.mul_succ]; omega, by omega, fun a b hx h => ?_⟩
    have h0 := h x (by simp)
    obtain ⟨b1, b2⟩ := a4 a b (List.Pairwise.of_cons hx) fun y hy => h y (by simp [hy])
    rw [List.filter_cons_of_neg (by simpa using h0)]
    refine ⟨b1, fun ha => ?_⟩
    have hb : b ≤ x := by have := ha x (by simp); omega
    rw [List.filter_eq_nil_iff.2 fun y hy => by have := List.rel_of_pairwise_cons hx hy; simp; omega]
    simp
  | x :: xs, k + 1, hk => by
    obtain ⟨a1, a2, a3, a4⟩ := everyFrom_spec s xs k (by omega)
    simp only [everyFrom, val_bind, cost_bind, cost_tick, List.length_cons]
    refine ⟨a1.trans (List.sublist_cons_self _ _), by omega, by omega, fun a b hx h => ?_⟩
    obtain ⟨b1, b2⟩ := a4 a b (List.Pairwise.of_cons hx) h
    by_cases c : a < x ∧ x < b
    · rw [List.filter_cons_of_pos (by simpa using c), List.length_cons]
      have := b2 fun y hy => c.1.trans (List.rel_of_pairwise_cons hx hy)
      exact ⟨by omega, fun _ => by omega⟩
    · rw [List.filter_cons_of_neg (by simpa using c)]
      exact ⟨b1, fun ha => (b2 fun y hy => ha y (by simp [hy])).trans (Nat.le_succ _)⟩

/-- **Every `h`-th element.** -/
theorem every_spec {h : ℕ} (hh : 1 ≤ h) (xs : List ℤ) : let r := every h xs
    r.val.Sublist xs ∧ h * r.val.length ≤ xs.length ∧ r.cost = xs.length + 1 ∧
      ∀ a b : ℤ, xs.Pairwise (· < ·) → (∀ y ∈ r.val, ¬ (a < y ∧ y < b)) → (xs.filter fun x => decide (a < x ∧ x < b)).length < h := by
  obtain ⟨a1, a2, a3, a4⟩ := everyFrom_spec (h - 1) xs (h - 1) le_rfl
  rw [Nat.sub_add_cancel hh] at a2
  exact ⟨a1, by simp only [every]; omega, a3, fun a b h1 h2 => by have := (a4 a b h1 h2).1; omega⟩

/-- **The marks of one piece.** -/
theorem takeIn_spec {a b : ℤ} (hab : a < b) : ∀ (qs acc : List Point) (k : ℕ), qs.Pairwise (fun p q => p.1 < q.1) → k = qs.length → let r := takeIn a b k qs acc
    let t := qs.filter fun p => decide (b ≤ p.1)
    r.val = (((inside a b qs).map Prod.fst ++ [b], (inside a b qs).reverse ++ acc), t.length, t) ∧ r.cost + t.length ≤ qs.length + 1
  | [], acc, k, _, hk => by subst hk; simp [takeIn, Route.inside]
  | p :: qs, acc, k, hq, hk => by
    have h := fun q hq' => List.rel_of_pairwise_cons hq (a' := q) hq'
    have hk' : k - 1 = qs.length := by rw [hk]; simp
    by_cases c : p.1 ≤ a
    · obtain ⟨a1, a2⟩ := takeIn_spec hab qs acc (k - 1) (List.Pairwise.of_cons hq) hk'
      simp only [takeIn, c, ↓reduceIte, val_bind, cost_bind, cost_tick, a1, Route.inside, List.length_cons]
      rw [List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_neg (by simp; omega)]
      exact ⟨rfl, by omega⟩
    · by_cases c' : p.1 < b
      · obtain ⟨a1, a2⟩ := takeIn_spec hab qs (p :: acc) (k - 1) (List.Pairwise.of_cons hq) hk'
        simp only [takeIn, c, c', ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a1, Route.inside, List.length_cons]
        rw [List.filter_cons_of_pos (by simp; omega), List.filter_cons_of_neg (by simp; omega)]
        exact ⟨by simp, by omega⟩
      · have e1 : inside a b (p :: qs) = [] := List.filter_eq_nil_iff.2 fun q hq' => by
          rcases List.mem_cons.1 hq' with rfl | hq'
          · simp; omega
          · have := h q hq'; simp; omega
        have e2 : (p :: qs).filter (fun p => decide (b ≤ p.1)) = p :: qs := List.filter_eq_self.2 fun q hq' => by
          rcases List.mem_cons.1 hq' with rfl | hq'
          · simp; omega
          · have := h q hq'; simp; omega
        simp only [takeIn, c, c', ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, e1, e2, hk]
        exact ⟨by simp, by omega⟩

end RangeLIS.BelowHalf.Route
