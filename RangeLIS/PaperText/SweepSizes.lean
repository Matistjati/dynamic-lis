import RangeLIS.PaperText.SweepCostIns

/-!
# The numbers `k`, `h`, `r`, and the size of the array

**Paper:** `eq:sweep-numbers` and "The tree".  Here `k = 4 l + 8`, where `l` is the least number with `2^l > n + 2` (the text has `k = 2 Lg + 4`), `h ≥ 2` is the least number with `h k^h > n`, a page has `P = 2 h + 2` positions, and `r = 16 h k + 1`.  The capacities are `C h = F h = h k^h` and `C i = F i + 2 τ (i + 1)`, with `τ i = ⌊C i / (16 h k)⌋ + 1`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap

/-! ### The program that finds them -/

/-- The least `i` from the present one on with `w i b^i > n`, where `w i` is `i` or `1`; `pw = b^i`.  (`fuel` is only for the recursion.) -/
def upS (t : Bool) (b n : ℕ) : ℕ → ℕ → ℕ → Steps ℕ
  | 0, i, _ => do tick; return i
  | f + 1, i, pw => do
    tick
    if n < (if t then i else 1) * pw then return i
    else upS t b n f (i + 1) (pw * b)

/-- The numbers for lists of at most `n` places. -/
def parS (n : ℕ) : Steps Par := do
  let l ← upS false 2 (n + 2) (n + 3) 0 1
  let k := 4 * l + 8
  let h ← upS true k n l 2 (k * k)
  return ⟨k, h, 16 * h * k + 1, 2 * h + 2⟩

theorem upS_spec (t : Bool) (b n : ℕ) : ∀ (f i pw : ℕ), pw = b ^ i → (∃ j, i ≤ j ∧ j < i + f ∧ n < (if t then j else 1) * b ^ j) →
    let j := (upS t b n f i pw).val
    i ≤ j ∧ n < (if t then j else 1) * b ^ j ∧ (∀ s, i ≤ s → s < j → (if t then s else 1) * b ^ s ≤ n) ∧ (upS t b n f i pw).cost = j - i + 1
  | 0, i, pw, _, ⟨j, h1, h2, _⟩ => by omega
  | f + 1, i, pw, e, ⟨j, h1, h2, h3⟩ => by
    subst e
    by_cases c : n < (if t then i else 1) * b ^ i
    · have : (upS t b n (f + 1) i (b ^ i)).val = i ∧ (upS t b n (f + 1) i (b ^ i)).cost = 1 := by
        constructor <;> simp only [upS, val_bind, cost_bind, cost_tick, c, if_true] <;> rfl
      simp only [this]
      exact ⟨le_rfl, c, fun s a b => by omega, by omega⟩
    · have ne : i ≠ j := fun h => c (h ▸ h3)
      obtain ⟨a1, a2, a3, a4⟩ := upS_spec t b n f (i + 1) (b ^ i * b) (pow_succ b i).symm ⟨j, by omega, by omega, h3⟩
      have : (upS t b n (f + 1) i (b ^ i)).val = (upS t b n f (i + 1) (b ^ i * b)).val ∧ (upS t b n (f + 1) i (b ^ i)).cost = 1 + (upS t b n f (i + 1) (b ^ i * b)).cost := by
        constructor <;> simp only [upS, val_bind, cost_bind, cost_tick, c, if_false]
      simp only [this]
      refine ⟨by omega, a2, fun s h h' => ?_, by omega⟩
      rcases Nat.eq_or_lt_of_le h with rfl | h
      · exact Nat.le_of_not_lt c
      · exact a3 s h h'

/-- What is needed of the numbers. -/
structure Nice (n l : ℕ) (p : Par) : Prop where
  l2 : 2 ≤ l
  small : ∀ j, n + 2 < 2 ^ j → l ≤ j
  k : p.k = 4 * l + 8
  h2 : 2 ≤ p.h
  hl : p.h ≤ l
  big : n < p.h * p.k ^ p.h
  least : p.h * p.k ^ p.h ≤ 2 * p.k ^ 2 * (n + 1)
  r : p.r = 16 * p.h * p.k + 1
  P : p.P = 2 * p.h + 2

theorem parS_spec (n : ℕ) : ∃ l, Nice n l (parS n).val ∧ (parS n).cost ≤ 2 * l + 2 := by
  obtain ⟨-, a2, a3, a4⟩ := upS_spec false 2 (n + 2) (n + 3) 0 1 (pow_zero 2).symm ⟨n + 2, Nat.zero_le _, by omega, by simpa using Nat.lt_two_pow_self⟩
  generalize hl : (upS false 2 (n + 2) (n + 3) 0 1).val = l at a2 a3 a4
  simp only [Bool.false_eq_true, if_false, one_mul] at a2 a3
  have l2 : 2 ≤ l := by
    by_contra c
    have : 2 ^ l ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have kl : n < l * (4 * l + 8) ^ l := by
    have : 2 ^ l ≤ (4 * l + 8) ^ l := Nat.pow_le_pow_left (by omega) l
    have : 1 * (4 * l + 8) ^ l ≤ l * (4 * l + 8) ^ l := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨b1, b2, b3, b4⟩ := upS_spec true (4 * l + 8) n l 2 ((4 * l + 8) * (4 * l + 8)) (sq _).symm ⟨l, l2, by omega, by simpa using kl⟩
  generalize hh : (upS true (4 * l + 8) n l 2 ((4 * l + 8) * (4 * l + 8))).val = h at b1 b2 b3 b4
  simp only [if_true] at b2 b3
  have hle : h ≤ l := by
    by_contra c
    have := b3 l l2 (by omega); omega
  have e : (parS n).val = ⟨4 * l + 8, h, 16 * h * (4 * l + 8) + 1, 2 * h + 2⟩ := by simp only [parS, val_bind, hl, hh]; rfl
  refine ⟨l, ?_, by simp only [parS, val_bind, cost_bind, hl, hh, cost_pure]; omega⟩
  rw [e]
  refine ⟨l2, fun j hj => ?_, rfl, b1, hle, b2, ?_, rfl, rfl⟩
  · by_contra c
    have := a3 j (Nat.zero_le _) (by omega); omega
  · show h * (4 * l + 8) ^ h ≤ 2 * (4 * l + 8) ^ 2 * (n + 1)
    generalize 4 * l + 8 = k at *
    rcases Nat.eq_or_lt_of_le b1 with rfl | h3
    · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    · obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
      have := b3 g (by omega) (Nat.lt_succ_self g)
      calc (g + 1) * k ^ (g + 1) ≤ (2 * g) * k ^ (g + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * k * (g * k ^ g) := by ring
        _ ≤ 2 * k * n := Nat.mul_le_mul_left _ this
        _ ≤ 2 * k ^ 2 * (n + 1) := by nlinarith [Nat.zero_le k, Nat.zero_le (k * k * n), Nat.le_self_pow (two_ne_zero) k, Nat.mul_le_mul_right n (Nat.le_self_pow (two_ne_zero) k)]

/-! ### The capacities -/

def capD (p : Par) : ℕ → ℕ
  | 0 => p.F p.h
  | j + 1 => p.F (p.h - (j + 1)) + 2 * (capD p j / (16 * p.h * p.k) + 1)

def capC (p : Par) (i : ℕ) : ℕ := capD p (p.h - i)
def capT (p : Par) (i : ℕ) : ℕ := capC p i / (16 * p.h * p.k) + 1

theorem capC_step (p : Par) {i : ℕ} (hi : i < p.h) : capC p i = p.F i + 2 * capT p (i + 1) := by
  obtain ⟨j, hj⟩ : ∃ j, p.h - i = j + 1 := ⟨p.h - i - 1, by omega⟩
  rw [capC, hj, capD, capT, capC, show p.h - (j + 1) = i by omega, show p.h - (i + 1) = j by omega]

variable {n l : ℕ} {p : Par}

theorem Nice.tau (N : Nice n l p) : ∀ j i, i + 1 + j = p.h → 4 * capT p (i + 1) ≤ p.k ^ i + 4 := by
  have h2 := N.h2
  have hk : 16 ≤ p.k := by have := N.k; have := N.l2; omega
  have fin : ∀ i, i + 1 ≤ p.h → capC p (i + 1) ≤ 2 * p.F (i + 1) → 4 * capT p (i + 1) ≤ p.k ^ i + 4 := fun i hi hc => by
    have h1 : 2 * p.F (i + 1) ≤ 4 * p.h * p.k ^ (i + 1) := by
      unfold Par.F
      calc 2 * (p.k ^ (i + 1) * (2 * p.h - (i + 1))) ≤ 2 * (p.k ^ (i + 1) * (2 * p.h)) := by gcongr; omega
        _ = _ := by ring
    have h3 : 4 * (capC p (i + 1) / (16 * p.h * p.k)) ≤ p.k ^ i := by
      have h4 := Nat.div_mul_le_self (capC p (i + 1)) (16 * p.h * p.k)
      have pos : 0 < 4 * p.h * p.k := by positivity
      refine Nat.le_of_mul_le_mul_left ?_ pos
      calc 4 * p.h * p.k * (4 * (capC p (i + 1) / (16 * p.h * p.k))) = capC p (i + 1) / (16 * p.h * p.k) * (16 * p.h * p.k) := by ring
        _ ≤ 4 * p.h * p.k ^ (i + 1) := h4.trans (hc.trans h1)
        _ = _ := by ring
    unfold capT; omega
  intro j
  induction j with
  | zero =>
    intro i hi
    refine fin i (by omega) ?_
    have : capC p (i + 1) = p.F (i + 1) := by rw [capC, show p.h - (i + 1) = 0 by omega, capD, show i + 1 = p.h by omega]
    omega
  | succ j ih =>
    intro i hi
    refine fin i (by omega) ?_
    have h1 := ih (i + 1) (by omega)
    rw [capC_step p (by omega)]
    have h3 : 3 * p.k ^ (i + 1) ≤ p.F (i + 1) := by
      unfold Par.F; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    have : 1 ≤ p.k ^ (i + 1) := Nat.one_le_pow _ _ (by omega)
    omega

/-- **`eq:sweep-numbers`.** -/
theorem Nice.sizes (N : Nice n l p) : Sizes p (capC p) (capT p) := by
  have h2 := N.h2
  have hk : 16 ≤ p.k := by have := N.k; have := N.l2; omega
  have ta : ∀ i, i < p.h → 4 * capT p (i + 1) ≤ p.k ^ i + 4 := fun i hi => N.tau (p.h - (i + 1)) i (by omega)
  have top : capC p p.h = p.F p.h := by rw [capC, Nat.sub_self, capD]
  have p1 : ∀ i, 1 ≤ p.k ^ i := fun i => Nat.one_le_pow _ _ (by omega)
  have f3 : ∀ i, i < p.h → 3 * p.k ^ i ≤ p.F i := fun i hi => by unfold Par.F; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have st : ∀ i, i < p.h → p.k * p.F i = p.F (i + 1) + p.k ^ (i + 1) := fun i hi => by
    unfold Par.F
    obtain ⟨u, hu⟩ : ∃ u, 2 * p.h - i = u + 1 := ⟨2 * p.h - i - 1, by omega⟩
    rw [hu, show 2 * p.h - (i + 1) = u by omega]; ring
  have ks : ∀ i, 16 * p.k ^ i ≤ p.k ^ (i + 1) := fun i => by rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hk
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => (capC_step p hi).ge, fun i hi => ?_, fun i hi a ha => ?_, ?_, by rw [N.r]; omega⟩
  · have := ta i hi; have := f3 i hi; have := p1 i; omega
  · have := ta i hi; have := p1 i; have := ks i
    rw [st i hi]
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hi) with e | h
    · have e : i + 1 = p.h := e
      have : capC p (i + 1) = p.F (i + 1) := by rw [e, top]
      omega
    · have h : i + 1 < p.h := h
      have := ta (i + 1) h
      rw [capC_step p h]; omega
  · rw [st i hi]; omega
  · rcases Nat.eq_or_lt_of_le hi with rfl | h
    · exact top.ge
    · rw [capC_step p h]; omega
  · rw [N.r, Nat.add_sub_cancel] at ha
    unfold capT
    exact Nat.succ_le_succ ((Nat.le_div_iff_mul_le (by positivity)).2 (by rw [Nat.mul_comm]; exact ha))
  · have := ta 0 (by omega)
    rw [capC_step p (by omega), N.P, Par.F]
    simp only [pow_zero, Nat.sub_zero, Nat.one_mul] at *; omega

theorem Nice.top (N : Nice n l p) : n + 1 ≤ p.F p.h ∧ capC p p.h = p.F p.h := by
  refine ⟨?_, by rw [capC, Nat.sub_self, capD]⟩
  have := N.big
  unfold Par.F; rw [show 2 * p.h - p.h = p.h by omega, Nat.mul_comm]; omega

/-- **The array has `O(n Lg²)` positions.** -/
theorem Nice.size (N : Nice n l p) : p.sz p.h ≤ 12 * p.k ^ 2 * (n + 1) := by
  have h2 := N.h2
  have key : (p.k + 2) ^ p.h ≤ 2 * p.k ^ p.h := by
    have k0 : (0 : ℝ) < p.k + 2 := by positivity
    have kh : (4 * p.h : ℝ) ≤ p.k + 2 := by exact_mod_cast (show 4 * p.h ≤ p.k + 2 by have := N.k; have := N.hl; omega)
    have b := one_add_mul_le_pow (a := -(2 / ((p.k : ℝ) + 2))) (by rw [neg_le_neg_iff, div_le_iff₀ k0]; have : (0 : ℝ) ≤ p.k := Nat.cast_nonneg _; linarith) p.h
    have e : 1 + -(2 / ((p.k : ℝ) + 2)) = p.k / (p.k + 2) := by field_simp; ring
    have b2 : (p.h : ℝ) * -(2 / ((p.k : ℝ) + 2)) ≥ -(1 / 2) := by
      rw [mul_neg, ge_iff_le, neg_le_neg_iff, ← mul_div_assoc, div_le_iff₀ k0]; linarith
    rw [e, div_pow] at b
    have b3 : (1 / 2 : ℝ) ≤ (p.k : ℝ) ^ p.h / ((p.k : ℝ) + 2) ^ p.h := by linarith
    rw [le_div_iff₀ (by positivity)] at b3
    have : ((p.k : ℝ) + 2) ^ p.h ≤ 2 * (p.k : ℝ) ^ p.h := by linarith
    exact_mod_cast this
  unfold Par.sz Par.K
  calc (p.k + 2) ^ p.h * p.P ≤ 2 * p.k ^ p.h * (3 * p.h) := Nat.mul_le_mul key (by rw [N.P]; omega)
    _ = 6 * (p.h * p.k ^ p.h) := by ring
    _ ≤ 6 * (2 * p.k ^ 2 * (n + 1)) := Nat.mul_le_mul_left _ N.least
    _ = _ := by ring

end RangeLIS.PaperText.Sweep
