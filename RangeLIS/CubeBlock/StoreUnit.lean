module

public import RangeLIS.CubeBlock.StorePrice

/-!
# A counted binary search on integers (and, by import, computing with prices)

For all parts of the cube proof: this one import gives the price lemmas of `StorePrice.lean` too. Namespace `DynLIS.CubeBlock.K3`.

`first lo hi p` is the first integer in `lo … hi` whose test is true (`hi + 1` if none), for a test that stays true once it is true;
`last lo hi p` is the last one whose test is true (`lo - 1` if none), for a test that stays false once it is false. Values: `first_iff`,
`last_iff`; for a test that is not monotone, `first_edge`. Steps: at most `lg (hi - lo)` tests, one step for each and one at the end.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K3

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps

/-! ### Binary search on integers -/

/-- The first integer in `lo … hi` whose test is true, `hi + 1` if there is none. -/
def first (lo hi : ℤ) (p : ℤ → Steps Bool) : Run ℤ := do
  tick
  if h : lo ≤ hi then
    let b ← p ((lo + hi) / 2)
    if b then first lo ((lo + hi) / 2 - 1) p else first ((lo + hi) / 2 + 1) hi p
  else return hi + 1
termination_by (hi + 1 - lo).toNat
decreasing_by all_goals omega

/-- The last integer in `lo … hi` whose test is true, `lo - 1` if there is none. -/
def last (lo hi : ℤ) (p : ℤ → Steps Bool) : Run ℤ := do
  let r ← first lo hi fun i => do
    let b ← p i
    return !b
  return r - 1

theorem first_empty {lo hi : ℤ} (p : ℤ → Run Bool) (h : hi < lo) : (first lo hi p).val = hi + 1 := by
  rw [first]; simp [not_le.2 h]

/-- For every test: the result is in range, its own test is true, and the test before it is false. -/
theorem first_edge (p : ℤ → Run Bool) : ∀ (k : ℕ) (lo hi : ℤ), (hi + 1 - lo).toNat ≤ k → lo ≤ hi + 1 →
    lo ≤ (first lo hi p).val ∧ (first lo hi p).val ≤ hi + 1 ∧ ((first lo hi p).val ≤ hi → (p (first lo hi p).val).val = true) ∧
      (lo < (first lo hi p).val → (p ((first lo hi p).val - 1)).val = false) := by
  intro k
  induction k with
  | zero => intro lo hi h h'; rw [first_empty p (by omega)]; exact ⟨h', le_rfl, fun h => by omega, fun h => by omega⟩
  | succ k ih =>
    intro lo hi h h'
    by_cases hl : lo ≤ hi
    · rw [first]
      simp only [hl, ↓reduceDIte, val_bind, val_ite]
      generalize hm : (lo + hi) / 2 = m
      cases hb : (p m).val
      · obtain ⟨a, b, c, d⟩ := ih (m + 1) hi (by omega) (by omega)
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by omega, b, c, fun _ => ?_⟩
        rcases a.lt_or_eq with a | a
        · exact d a
        · rw [← a, add_sub_cancel_right]; exact hb
      · obtain ⟨a, b, c, d⟩ := ih lo (m - 1) (by omega) (by omega)
        simp only [↓reduceIte]
        refine ⟨a, by omega, fun _ => ?_, d⟩
        rcases b.lt_or_eq with b | b
        · exact c (by omega)
        · rw [b, sub_add_cancel]; exact hb
    · rw [first_empty p (by omega)]; exact ⟨h', le_rfl, fun h => by omega, fun h => by omega⟩

theorem first_range (p : ℤ → Run Bool) {lo hi : ℤ} (h : lo ≤ hi + 1) : lo ≤ (first lo hi p).val ∧ (first lo hi p).val ≤ hi + 1 :=
  let ⟨a, b, _⟩ := first_edge p _ lo hi le_rfl h; ⟨a, b⟩

/-- The test stays true once it is true. -/
def Up (lo hi : ℤ) (p : ℤ → Run Bool) : Prop := ∀ i j, lo ≤ i → i ≤ j → j ≤ hi → (p i).val = true → (p j).val = true

/-- The test stays false once it is false. -/
def Down (lo hi : ℤ) (p : ℤ → Run Bool) : Prop := ∀ i j, lo ≤ i → i ≤ j → j ≤ hi → (p j).val = true → (p i).val = true

/-- **Value of the search**: a test in the range is true exactly from the result on. -/
theorem first_iff {p : ℤ → Run Bool} {lo hi : ℤ} (hp : Up lo hi p) {i : ℤ} (h1 : lo ≤ i) (h2 : i ≤ hi) :
    (p i).val = true ↔ (first lo hi p).val ≤ i := by
  obtain ⟨a, b, c, d⟩ := first_edge p _ lo hi le_rfl (by omega)
  constructor
  · intro h
    by_contra hlt
    have := hp i ((first lo hi p).val - 1) h1 (by omega) (by omega) h
    rw [d (by omega)] at this; exact absurd this (by simp)
  · intro h; exact hp _ i a h h2 (c (by omega))

theorem first_eq {p : ℤ → Run Bool} {lo hi x : ℤ} (h1 : lo ≤ x) (h2 : x ≤ hi + 1) (hf : ∀ i, lo ≤ i → i < x → (p i).val = false)
    (ht : ∀ i, x ≤ i → i ≤ hi → (p i).val = true) : (first lo hi p).val = x := by
  obtain ⟨a, b, c, d⟩ := first_edge p _ lo hi le_rfl (by omega)
  rcases lt_trichotomy (first lo hi p).val x with h | h | h
  · have := c (by omega); rw [hf _ a h] at this; exact absurd this (by simp)
  · exact h
  · have := d (by omega); rw [ht _ (by omega) (by omega)] at this; exact absurd this (by simp)

/-- Equal tests in the range, equal results. -/
theorem first_congr {p q : ℤ → Run Bool} {lo hi : ℤ} (hp : Up lo hi p) (h : ∀ i, lo ≤ i → i ≤ hi → (p i).val = (q i).val) :
    (first lo hi p).val = (first lo hi q).val := by
  by_cases hl : lo ≤ hi + 1
  · obtain ⟨a, b⟩ := first_range p hl
    refine (first_eq a b (fun i h1 h2 => ?_) fun i h1 h2 => ?_).symm
    · rw [← h i h1 (by omega), ← Bool.not_eq_true, first_iff hp h1 (by omega)]; omega
    · rw [← h i (by omega) h2, first_iff hp (by omega) h2]; exact h1
  · rw [first_empty p (by omega), first_empty q (by omega)]

theorem first_cost_aux {p : ℤ → Run Bool} {κ : ℕ} : ∀ (k : ℕ) (lo hi : ℤ), (∀ i, lo ≤ i → i ≤ hi → (p i).cost ≤ κ) →
    (hi + 1 - lo).toNat < 2 ^ k → (first lo hi p).cost ≤ k * (κ + 1) + 1 := by
  intro k
  induction k with
  | zero =>
    intro lo hi _ h
    rw [pow_zero] at h
    have hl : ¬ lo ≤ hi := by omega
    rw [first]; simp [hl]
  | succ k ih =>
    intro lo hi hc h
    rw [pow_succ] at h
    rw [first]
    by_cases hl : lo ≤ hi
    · have h1 := hc ((lo + hi) / 2) (by omega) (by omega)
      have a := ih lo ((lo + hi) / 2 - 1) (fun i h1 h2 => hc i h1 (by omega)) (by omega)
      have b := ih ((lo + hi) / 2 + 1) hi (fun i h1 h2 => hc i (by omega) h2) (by omega)
      simp only [hl, ↓reduceDIte, cost_bind, cost_tick, cost_ite, Nat.add_mul, Nat.one_mul]
      split_ifs <;> omega
    · simp [hl]

/-- **Cost of the search**: at most `lg (hi - lo)` tests, one step for each and one at the end. -/
theorem first_cost {p : ℤ → Run Bool} {κ : ℕ} {lo hi : ℤ} (hc : ∀ i, lo ≤ i → i ≤ hi → (p i).cost ≤ κ) :
    (first lo hi p).cost ≤ lg (hi - lo).toNat * (κ + 1) + 1 :=
  first_cost_aux _ lo hi hc (by have := lt_two_pow_lg (hi - lo).toNat; omega)

theorem first_cost_le {p : ℤ → Run Bool} {κ N : ℕ} {lo hi : ℤ} (hN : hi - lo ≤ N) (hc : ∀ i, lo ≤ i → i ≤ hi → (p i).cost ≤ κ) :
    (first lo hi p).cost ≤ lg N * (κ + 1) + 1 := by
  have := first_cost hc
  have h : lg (hi - lo).toNat ≤ lg N := lg_mono (by omega)
  calc _ ≤ _ := this
    _ ≤ _ := by gcongr

theorem last_range (p : ℤ → Run Bool) {lo hi : ℤ} (h : lo ≤ hi + 1) : lo - 1 ≤ (last lo hi p).val ∧ (last lo hi p).val ≤ hi := by
  have := first_range (fun i => do let b ← p i; return !b) h
  simp only [last, val_bind, val_pure]; omega

/-- **Value of `last`**: a test in the range is true exactly up to the result. -/
theorem last_iff {p : ℤ → Run Bool} {lo hi : ℤ} (hp : Down lo hi p) {i : ℤ} (h1 : lo ≤ i) (h2 : i ≤ hi) :
    (p i).val = true ↔ i ≤ (last lo hi p).val := by
  have hu : Up lo hi fun i => do let b ← p i; return !b := fun i j a b c h => by
    simp only [val_bind, val_pure, Bool.not_eq_true'] at h ⊢
    rw [← Bool.not_eq_true] at h ⊢
    exact fun h' => h (hp i j a b c h')
  have := first_iff hu h1 h2
  simp only [val_bind, val_pure, Bool.not_eq_true'] at this
  rw [← Bool.not_eq_false, this]
  simp only [last, val_bind, val_pure]; omega

theorem last_eq {p : ℤ → Run Bool} {lo hi x : ℤ} (h1 : lo - 1 ≤ x) (h2 : x ≤ hi) (ht : ∀ i, lo ≤ i → i ≤ x → (p i).val = true)
    (hf : ∀ i, x < i → i ≤ hi → (p i).val = false) : (last lo hi p).val = x := by
  have := first_eq (p := fun i => do let b ← p i; return !b) (lo := lo) (hi := hi) (x := x + 1) (by omega) (by omega)
    (fun i a b => by simp [ht i a (by omega)]) (fun i a b => by simp [hf i (by omega) b])
  simp only [last, val_bind, val_pure, this]; omega

theorem last_cost_le {p : ℤ → Run Bool} {κ N : ℕ} {lo hi : ℤ} (hN : hi - lo ≤ N) (hc : ∀ i, lo ≤ i → i ≤ hi → (p i).cost ≤ κ) :
    (last lo hi p).cost ≤ lg N * (κ + 1) + 1 := by
  simp only [last, cost_bind, cost_pure, add_zero]
  exact first_cost_le hN fun i a b => by simpa using hc i a b

end DynLIS.CubeBlock.K3
