import RangeLIS.CubeOuter.Spec

/-!
# Numbers that a program computes, with counted steps

A program that gets only `n` and constants computes its parameters itself.  Here are the programs for them.

| number | program | how |
|---|---|---|
| `⌊log₂ m⌋`, `lg n`, `⌈log₂ m⌉` | `logT`, `lgT`, `clogT` | by halving |
| `x^k` | `powT` | `k` products |
| smallest `x` with `n ≤ S x^r` | `rootT` | binary search; `capT` cuts each product at `n`, so no number is greater than `n²` |
| `⌈n^(1/r)⌉`, `⌈m^(p/r)⌉` | `rootT`, `ratT` | `root_rpow`, `ratT_spec`; `m^p` has `p` times the bits of `m`, and `p` is a constant |

The first part comes from the short proof (`RangeLIS/Short/ShortUniformNums.lean`, namespace `RangeLIS.Short`). Here it has its own namespace, `RangeLIS.PaperText.Uni`, so both files can be imported together.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Uni

open Steps
open DynLIS.CubeOuter (lg)

/-! ### Logarithm and powers -/

/-- `⌊log₂ m⌋` by halving; the first number is fuel. -/
def logT : ℕ → ℕ → Steps ℕ
  | 0, _ => do tick; return 0
  | f + 1, m => do
    tick
    if m < 2 then return 0
    else
      let r ← logT f (m / 2)
      return r + 1

theorem logT_spec : ∀ f m : ℕ, m ≤ f + 1 → (logT f m).val = Nat.log 2 m ∧ (logT f m).cost ≤ Nat.log 2 m + 1
  | 0, m, h => by
    have e : Nat.log 2 m = 0 := Nat.log_of_lt (by omega)
    simp [logT, e]
  | f + 1, m, h => by
    by_cases c : m < 2
    · have e : Nat.log 2 m = 0 := Nat.log_of_lt c
      simp [logT, e, c]
    · obtain ⟨h1, h2⟩ := logT_spec f (m / 2) (by omega)
      have e : Nat.log 2 m = Nat.log 2 (m / 2) + 1 := Nat.log_of_one_lt_of_le one_lt_two (by omega)
      simp only [logT, c, if_false, val_bind, val_pure, cost_bind, cost_tick, cost_pure, e]
      omega

/-- `lg n`. -/
def lgT (n : ℕ) : Steps ℕ := do
  let r ← logT (n + 2) (n + 2)
  return r + 1

theorem lg_eq (n : ℕ) : lg n = Nat.log 2 (n + 2) + 1 := by unfold lg; omega

theorem lgT_spec (n : ℕ) : (lgT n).val = lg n ∧ (lgT n).cost ≤ lg n := by
  obtain ⟨h1, h2⟩ := logT_spec (n + 2) (n + 2) (by omega)
  rw [lg_eq]
  exact ⟨congrArg (· + 1) h1, h2⟩

/-- `x^k`. -/
def powT (x : ℕ) : ℕ → Steps ℕ
  | 0 => do tick; return 1
  | k + 1 => do
    tick
    let r ← powT x k
    return r * x

theorem powT_spec (x : ℕ) : ∀ k : ℕ, (powT x k).val = x ^ k ∧ (powT x k).cost = k + 1
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := powT_spec x k
    refine ⟨by simp only [powT, val_bind, val_pure, h1, pow_succ], ?_⟩
    simp only [powT, cost_bind, cost_tick, cost_pure, h2]
    omega

/-! ### Roots -/

/-- `min(n, acc x^r)`: every product is cut at `n`. -/
def capT (n x : ℕ) : ℕ → ℕ → Steps ℕ
  | 0, acc => do tick; return acc
  | r + 1, acc => do
    tick
    capT n x r (min n (acc * x))

theorem capT_spec (n x : ℕ) : ∀ r acc : ℕ, (n ≤ (capT n x r (min n acc)).val ↔ n ≤ acc * x ^ r) ∧ (capT n x r (min n acc)).cost = r + 1
  | 0, acc => by simp [capT]
  | r + 1, acc => by
    obtain ⟨h1, h2⟩ := capT_spec n x r (min n acc * x)
    refine ⟨?_, by simp only [capT, cost_bind, cost_tick, h2]; omega⟩
    simp only [capT, val_bind]
    rw [h1]
    rcases le_total acc n with h | h
    · rw [min_eq_right h, pow_succ', mul_assoc]
    · rw [min_eq_left h, pow_succ', mul_assoc]
      refine ⟨fun a => a.trans (Nat.mul_le_mul_right _ h), fun a => ?_⟩
      rcases Nat.eq_zero_or_pos (x * x ^ r) with e | e
      · rw [e] at a ⊢; omega
      · exact Nat.le_mul_of_pos_right _ e

/-- "`n ≤ S m^r`?" -/
def okT (n r S m : ℕ) : Steps Bool := do
  let v ← capT n m r (min n S)
  return decide (n ≤ v)

theorem okT_spec (n r S m : ℕ) : ((okT n r S m).val = true ↔ n ≤ S * m ^ r) ∧ (okT n r S m).cost = r + 1 := by
  obtain ⟨h1, h2⟩ := capT_spec n m r S
  exact ⟨by simp only [okT, val_bind, val_pure, decide_eq_true_eq]; exact h1, by simp only [okT, cost_bind, cost_pure, h2]⟩

/-- Binary search between `lo` (too small) and `hi` (great enough). -/
def findT (n r S : ℕ) : ℕ → ℕ → ℕ → Steps ℕ
  | 0, _, hi => do tick; return hi
  | f + 1, lo, hi => do
    tick
    if hi ≤ lo + 1 then return hi
    else
      let b ← okT n r S ((lo + hi) / 2)
      if b then findT n r S f lo ((lo + hi) / 2) else findT n r S f ((lo + hi) / 2) hi

theorem findT_spec (n r S : ℕ) : ∀ f lo hi : ℕ, lo < hi → hi ≤ lo + 2 ^ f → ¬ n ≤ S * lo ^ r → n ≤ S * hi ^ r →
    let x := (findT n r S f lo hi).val
    (0 < x ∧ x ≤ hi ∧ n ≤ S * x ^ r ∧ ¬ n ≤ S * (x - 1) ^ r) ∧ (findT n r S f lo hi).cost ≤ (r + 2) * f + 1
  | 0, lo, hi, h, h', a, b => by
    have e : hi - 1 = lo := by rw [pow_zero] at h'; omega
    refine ⟨⟨(by omega : 0 < hi), le_refl hi, b, ?_⟩, by simp [findT]⟩
    show ¬ n ≤ S * (hi - 1) ^ r
    rw [e]; exact a
  | f + 1, lo, hi, h, h', a, b => by
    by_cases c : hi ≤ lo + 1
    · have e : hi - 1 = lo := by omega
      have v : (findT n r S (f + 1) lo hi).val = hi := by simp [findT, c]
      have w : (findT n r S (f + 1) lo hi).cost = 1 := by simp [findT, c]
      intro x
      have hx : x = hi := v
      rw [hx, w, e]
      exact ⟨⟨by omega, le_rfl, b, a⟩, by omega⟩
    · obtain ⟨o1, o2⟩ := okT_spec n r S ((lo + hi) / 2)
      have p : 2 ^ (f + 1) = 2 * 2 ^ f := pow_succ' ..
      have e : (r + 2) * (f + 1) + 1 = (r + 2) * f + 1 + (r + 2) := by ring
      by_cases d : n ≤ S * ((lo + hi) / 2) ^ r
      · obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := findT_spec n r S f lo ((lo + hi) / 2) (by omega) (by omega) a d
        have v : findT n r S (f + 1) lo hi = (do tick; let _ ← okT n r S ((lo + hi) / 2); findT n r S f lo ((lo + hi) / 2)) := by
          simp only [findT, c, if_false]
          refine congrArg (tick >>= ·) (funext fun _ => ?_)
          show (⟨_, _⟩ : Steps ℕ) = ⟨_, _⟩
          rw [o1.2 d]; rfl
        intro x
        have hx : x = (findT n r S f lo ((lo + hi) / 2)).val := (congrArg Steps.val v).trans rfl
        have hc : (findT n r S (f + 1) lo hi).cost = 1 + ((okT n r S ((lo + hi) / 2)).cost + (findT n r S f lo ((lo + hi) / 2)).cost) := (congrArg Steps.cost v).trans rfl
        rw [hx, hc, o2, e]
        exact ⟨⟨h1, h2.trans (by omega), h3, h4⟩, by omega⟩
      · obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := findT_spec n r S f ((lo + hi) / 2) hi (by omega) (by omega) d b
        have v : findT n r S (f + 1) lo hi = (do tick; let _ ← okT n r S ((lo + hi) / 2); findT n r S f ((lo + hi) / 2) hi) := by
          simp only [findT, c, if_false]
          refine congrArg (tick >>= ·) (funext fun _ => ?_)
          show (⟨_, _⟩ : Steps ℕ) = ⟨_, _⟩
          rw [Bool.eq_false_iff.2 (fun h => d (o1.1 h))]; rfl
        intro x
        have hx : x = (findT n r S f ((lo + hi) / 2) hi).val := (congrArg Steps.val v).trans rfl
        have hc : (findT n r S (f + 1) lo hi).cost = 1 + ((okT n r S ((lo + hi) / 2)).cost + (findT n r S f ((lo + hi) / 2) hi).cost) := (congrArg Steps.cost v).trans rfl
        rw [hx, hc, o2, e]
        exact ⟨⟨h1, h2, h3, h4⟩, by omega⟩

/-- **The smallest `x` with `n ≤ S x^r`**; `ℓ` is `lg n`. -/
def rootT (n r S ℓ : ℕ) : Steps ℕ := findT n r S ℓ 0 n

theorem lt_two_lg (n : ℕ) : n < 2 ^ lg n := by
  have := Nat.lt_pow_succ_log_self one_lt_two (n + 2)
  rw [lg_eq]
  exact (by omega : n < n + 2).trans this

theorem rootT_spec {n r S : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hS : 1 ≤ S) : let x := (rootT n r S (lg n)).val
    (0 < x ∧ x ≤ n ∧ n ≤ S * x ^ r ∧ ¬ n ≤ S * (x - 1) ^ r) ∧ (rootT n r S (lg n)).cost ≤ (r + 2) * lg n + 1 :=
  findT_spec n r S (lg n) 0 n hn (by have := lt_two_lg n; omega) (by rw [Nat.zero_pow hr]; omega)
    ((Nat.le_self_pow (by omega) n).trans (Nat.le_mul_of_pos_left _ hS))

/-- A number that is the smallest upper bound is the ceiling. -/
theorem ceil_of {y : ℝ} {x : ℕ} (h0 : 0 < x) (h1 : y ≤ x) (h2 : ¬ y ≤ ((x - 1 : ℕ) : ℝ)) : ⌈y⌉₊ = x := by
  refine le_antisymm (Nat.ceil_le.2 h1) (not_lt.1 fun h => h2 (Nat.ceil_le.1 (by omega)))

/-! ### Real powers -/

/-- **`⌈n^(1/r)⌉`.** -/
theorem root_rpow {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) : (rootT n r 1 (lg n)).val = ⌈(n : ℝ) ^ (1 / r : ℝ)⌉₊ := by
  obtain ⟨⟨h1, -, h3, h4⟩, -⟩ := rootT_spec hn hr le_rfl
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have key : ∀ m : ℕ, (n : ℝ) ^ (1 / r : ℝ) ≤ m ↔ n ≤ 1 * m ^ r := fun m => by
    rw [one_div, Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) r0, Real.rpow_natCast, one_mul]
    exact_mod_cast Iff.rfl
  exact (ceil_of h1 ((key _).2 h3) fun h => h4 ((key _).1 h)).symm

/-- `⌈m^(p/r)⌉`. -/
def ratT (p r m : ℕ) : Steps ℕ := do
  let x ← powT m p
  let l ← lgT x
  rootT x r 1 l

/-- `lg(m^p) ≤ p·lg m + 2`. -/
theorem lg_pow_le (m p : ℕ) : lg (m ^ p) ≤ p * lg m + 2 := by
  have h1 : m ^ p ≤ 2 ^ (p * lg m) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (lt_two_lg m).le p
  have h2 : m ^ p + 2 < 2 ^ (p * lg m + 2) := by
    have := Nat.one_le_two_pow (n := p * lg m)
    rw [pow_add]; omega
  have := Nat.log_lt_of_lt_pow (by omega) h2
  rw [lg_eq]; omega

/-- **The value of `ratT`, and its steps: `O(lg m)` for constants `p`, `r`.** -/
theorem ratT_spec {p r m : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) : (ratT p r m).val = ⌈(m : ℝ) ^ ((p : ℝ) / r)⌉₊ ∧ (ratT p r m).cost ≤ (r + 3) * (p * lg m + 2) + p + 2 := by
  obtain ⟨p1, p2⟩ := powT_spec m p
  have x1 : 1 ≤ m ^ p := Nat.one_le_pow _ _ hm
  obtain ⟨l1, l2⟩ := lgT_spec (m ^ p)
  have v : (ratT p r m).val = (rootT (m ^ p) r 1 (lg (m ^ p))).val := by simp only [ratT, val_bind, p1, l1]
  have c : (ratT p r m).cost = (p + 1) + ((lgT (m ^ p)).cost + (rootT (m ^ p) r 1 (lg (m ^ p))).cost) := by simp only [ratT, cost_bind, p1, p2, l1]
  refine ⟨?_, ?_⟩
  · rw [v, root_rpow x1 hr, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div]
  · rw [c]
    have h := (rootT_spec x1 hr le_rfl).2
    have h3 := Nat.mul_le_mul_left (r + 3) (lg_pow_le m p)
    have e : (r + 3) * lg (m ^ p) = (r + 2) * lg (m ^ p) + lg (m ^ p) := by ring
    omega

/-- `⌈log₂ m⌉`. -/
def clogT (m : ℕ) : Steps ℕ := do
  let r ← logT m (m - 1)
  return r + 1

theorem clogT_spec {m : ℕ} (hm : 2 ≤ m) : (clogT m).val = Nat.clog 2 m ∧ (clogT m).cost ≤ Nat.clog 2 m := by
  obtain ⟨h1, h2⟩ := logT_spec m (m - 1) (by omega)
  have e : Nat.clog 2 m = Nat.log 2 (m - 1) + 1 := by
    have key : ∀ k : ℕ, Nat.clog 2 m ≤ k ↔ Nat.log 2 (m - 1) + 1 ≤ k := fun k => by
      rw [Nat.clog_le_iff_le_pow one_lt_two, Nat.succ_le_iff, Nat.log_lt_iff_lt_pow one_lt_two (by omega)]; omega
    exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)
  rw [e]
  exact ⟨congrArg (· + 1) h1, h2⟩

end RangeLIS.PaperText.Uni
