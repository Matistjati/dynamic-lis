module

public import RangeLIS.Corridor.CostJobBase

/-!
# The steps of the list passes of `pointsWith` and `profilesWith`, and sums

* `hardAsks_cost`, …, `pair4_cost`: a pass costs the length and one step (the general passes are in `CostJobBase.lean`).
* `fill_runs`, `fill2_runs`: the number of runs after putting solved and open items together.
* `sum_zip_le`, `sum_forall₂_le`, `countP_forall₂_le`: sums over two lists.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.W6

open Steps

variable {α β γ : Type}

/-! ### Passes -/

theorem hardAsks_cost (l : List (Ask × Option ℤ)) : (hardAsks l).cost = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [hardAsks, ih]; omega

theorem hardParts_cost (l : List (Job × Option ℤ)) : (hardParts l).cost = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [hardParts, ih]; omega

theorem partAsks_cost (l : List Part) : (partAsks l).cost = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [partAsks, ih]; omega

theorem partHalves_cost (l : List (Part × Option (List Run))) : (partHalves l).cost = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [partHalves, ih]; omega

theorem pair4_cost : ∀ ps qs : List Path, (pair4 ps qs).cost ≤ qs.length + 1
  | [], _ => by simp [pair4]
  | [_], _ => by simp [pair4]
  | _ :: _ :: _, [] => by simp [pair4]
  | _ :: _ :: _, [_] => by simp [pair4]
  | _ :: _ :: ps, _ :: _ :: qs => by
    have := pair4_cost ps qs
    simp only [pair4, cost_bind, cost_tick, cost_pure, List.length_cons]; omega

/-! ### Runs -/

@[simp] theorem returned_nil : returned [] = 0 := rfl
@[simp] theorem returned_cons (r : List Run) (rs : List (List Run)) : returned (r :: rs) = r.length + returned rs := by
  simp [returned]

/-- Solved items have at most one run. -/
def One (l : List (Option (List Run))) : Prop := ∀ o ∈ l, ∀ r, o = some r → r.length ≤ 1

theorem One.tail {o : Option (List Run)} {l : List (Option (List Run))} (h : One (o :: l)) : One l :=
  fun o ho => h o (List.mem_cons_of_mem _ ho)

theorem fill_runs : ∀ (l : List (Option (List Run))) (s : List (List Run)), One l →
    returned (fill [] l s).val ≤ l.length + returned s
  | [], _, _ => by simp [fill]
  | some r :: l, s, h => by
    have h1 := fill_runs l s h.tail
    have h2 := h (some r) (by simp) r rfl
    simp only [fill, val_bind, val_pure, returned_cons, List.length_cons]; omega
  | none :: l, r :: s, h => by
    have h1 := fill_runs l s h.tail
    simp only [fill, val_bind, val_pure, returned_cons, List.length_cons]; omega
  | none :: l, [], h => by
    have h1 := fill_runs l [] h.tail
    simp only [fill, val_bind, val_pure, returned_cons, List.length_cons, List.length_nil]; omega

theorem fill2_runs : ∀ (l : List (Option (List Run))) (s : List (List Run)), One l →
    returned (fill2 l s).val ≤ l.length + returned s ∧ (fill2 l s).cost ≤ 2 * l.length + 1 + returned s
  | [], _, _ => by simp [fill2]
  | some r :: l, s, h => by
    have h1 := fill2_runs l s h.tail
    have h2 := h (some r) (by simp) r rfl
    simp only [fill2, val_bind, val_pure, cost_bind, cost_tick, cost_pure, returned_cons, List.length_cons]; omega
  | none :: l, r :: r' :: s, h => by
    have h1 := fill2_runs l s h.tail
    simp only [fill2, val_bind, val_pure, cost_bind, cost_tick, cost_pure, val_appendL, cost_appendL, returned_cons,
      List.length_cons, List.length_append]; omega
  | none :: l, [], h => by
    have h1 := fill2_runs l [] h.tail
    simp only [fill2, val_bind, val_pure, cost_bind, cost_tick, cost_pure, returned_cons, List.length_cons, List.length_nil]; omega
  | none :: l, [r], h => by
    have h1 := fill2_runs l [r] h.tail
    simp only [fill2, val_bind, val_pure, cost_bind, cost_tick, cost_pure, returned_cons, List.length_cons, List.length_nil] at h1 ⊢
    omega

/-! ### Sums -/

theorem sum_zip_le (c : α × β → ℕ) (f : α → ℕ) (g : β → ℕ) : ∀ (l : List α) (l' : List β), (∀ a ∈ l, ∀ b, c (a, b) ≤ f a + g b) →
    ((l.zip l').map c).sum ≤ (l.map f).sum + (l'.map g).sum
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: l, b :: l', h => by
    have h1 := sum_zip_le c f g l l' fun a ha => h a (by simp [ha])
    have h2 := h a (by simp) b
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]; omega

theorem sum_forall₂_le {R : α → β → Prop} {f : α → ℕ} {g : β → ℕ} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    (hf : ∀ a b, R a b → f a ≤ g b) : (l.map f).sum ≤ (l'.map g).sum := by
  induction h with
  | nil => simp
  | cons h0 _ ih =>
    have := hf _ _ h0
    simp only [List.map_cons, List.sum_cons]; omega

theorem countP_forall₂_le {R : α → β → Prop} {f : α → ℕ} {p : β → Bool} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    (hf : ∀ a b, R a b → p b = true → 1 ≤ f a) : l'.countP p ≤ (l.map f).sum := by
  induction h with
  | nil => simp
  | @cons a b _ _ h0 _ ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    by_cases hb : p b = true
    · have := hf _ _ h0 hb
      simp only [hb, ite_true]; omega
    · rw [ite_eq_right hb]; omega

theorem sum_filter_le (p : α → Bool) (f : α → ℕ) (l : List α) : ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.filter_cons]; split_ifs <;> simp <;> omega

/-- The items whose answers are open. -/
theorem open_zip_le (p : β → Bool) : ∀ (l : List α) (l' : List β), ((l.zip l').filter fun t => p t.2).length ≤ l'.countP p
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, b :: l' => by
    have := open_zip_le p l l'
    simp only [List.zip_cons_cons, List.filter_cons, List.countP_cons]
    cases p b <;> simp <;> omega

theorem sum_add (f g : α → ℕ) (l : List α) : (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_mul (c : ℕ) (f : α → ℕ) (l : List α) : (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_const (c : ℕ) (l : List α) : (l.map fun _ => c).sum = c * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_succ]; omega

theorem sum_le (f g : α → ℕ) (l : List α) (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a (by simp)
    have := ih fun b hb => h b (by simp [hb])
    simp only [List.map_cons, List.sum_cons]; omega

end RangeLIS.Corridor.Alg.W6
