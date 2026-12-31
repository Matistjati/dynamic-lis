module

public import RangeLIS.Corridor.Contracts

/-!
# The factor `Phi c n = 2^(c √(log n · log log n))`: it absorbs polylogarithms and is `n^{o(1)}`

With `L = lg n` and `rt n = ⌊√(L · lg L)⌋`, `Phi c n = 2 ^ (c · rt n)`.
* `phiStmt`: `PhiStmt` of `Corridor/Contracts.lean`.
-/

@[expose] public section

namespace RangeLIS.Corridor

/-- `⌊√(lg n · lg (lg n))⌋`. -/
def rt (n : ℕ) : ℕ := Nat.sqrt (lg n * lg (lg n))

theorem phi_eq (c n : ℕ) : Phi c n = 2 ^ (c * rt n) := rfl

/-! ### Logarithms -/

theorem two_le_lg (n : ℕ) : 2 ≤ lg n := by
  have : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
  unfold lg; omega

theorem lg_mono {m n : ℕ} (h : m ≤ n) : lg m ≤ lg n := Nat.succ_le_succ (Nat.log_mono_right (by omega))

theorem lt_two_pow_lg (n : ℕ) : n + 2 < 2 ^ lg n := Nat.lt_pow_succ_log_self (by norm_num) _

theorem two_pow_lg_le (n : ℕ) : 2 ^ lg n ≤ 2 * (n + 2) := by
  have := Nat.pow_log_le_self 2 (x := n + 2) (by omega)
  rw [lg, pow_succ]; omega

/-- `lg n ≤ e` if `n + 2 < 2 ^ e`. -/
theorem lg_le_of_lt {n e : ℕ} (h : n + 2 < 2 ^ e) : lg n ≤ e := Nat.log_lt_of_lt_pow (by omega) h

theorem lg_le (n : ℕ) : lg n ≤ n + 2 := lg_le_of_lt Nat.lt_two_pow_self

theorem lg_lg_le (n : ℕ) : lg (lg n) ≤ 2 * lg n := by
  have h1 := lg_le (lg n)
  have h2 := two_le_lg n
  omega

theorem one_le_rt (n : ℕ) : 1 ≤ rt n :=
  Nat.sqrt_pos.2 (Nat.mul_pos (by have := two_le_lg n; omega) (by have := two_le_lg (lg n); omega))

/-- A number whose square is at most `d² · lg n · lg (lg n)`. -/
theorem le_rt {n d x : ℕ} (h : x * x ≤ d * d * (lg n * lg (lg n))) : x ≤ 2 * d * rt n := by
  have h1 : lg n * lg (lg n) < (rt n + 1) * (rt n + 1) := Nat.lt_succ_sqrt _
  have h2 := one_le_rt n
  have h3 : x * x ≤ (d * (rt n + 1)) * (d * (rt n + 1)) := by
    calc _ ≤ d * d * ((rt n + 1) * (rt n + 1)) := h.trans (Nat.mul_le_mul_left _ h1.le)
      _ = _ := by ring
  have h4 := Nat.mul_self_le_mul_self_iff.1 h3
  calc x ≤ d * (rt n + 1) := h4
    _ ≤ d * (2 * rt n) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- `lg (lg n)`, times the height `h` of a tree: `h² lg (lg n) ≤ d² lg n`. -/
theorem height_mul_le {n d h : ℕ} (hh : h * h * lg (lg n) ≤ d * d * lg n) : h * lg (lg n) ≤ 2 * d * rt n := by
  refine le_rt ?_
  calc h * lg (lg n) * (h * lg (lg n)) = h * h * lg (lg n) * lg (lg n) := by ring
    _ ≤ d * d * lg n * lg (lg n) := Nat.mul_le_mul_right _ hh
    _ = _ := by ring

theorem lg_lg_le_rt (n : ℕ) : lg (lg n) ≤ 4 * rt n := by
  have := height_mul_le (n := n) (d := 2) (h := 1) (by have := lg_lg_le n; omega)
  simpa using this

/-! ### Rules for `Phi` -/

theorem one_le_phi (c n : ℕ) : 1 ≤ Phi c n := Nat.one_le_two_pow

theorem phi_mono {c c' : ℕ} (h : c ≤ c') (n : ℕ) : Phi c n ≤ Phi c' n :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ h)

/-- **Products.** -/
theorem phi_mul (c c' n : ℕ) : Phi c n * Phi c' n = Phi (c + c') n := by
  simp only [phi_eq, ← pow_add, Nat.add_mul]

/-- What is at most `2 ^ (k · rt n)` is absorbed. -/
theorem mul_phi_le {n k x : ℕ} (h : x ≤ 2 ^ (k * rt n)) (c : ℕ) : x * Phi c n ≤ Phi (c + k) n := by
  rw [Nat.add_comm, ← phi_mul]; exact Nat.mul_le_mul_right _ h

/-- **Constant factors**: `C ≤ 2 ^ k`. -/
theorem const_mul_phi {C k : ℕ} (h : C ≤ 2 ^ k) (c n : ℕ) : C * Phi c n ≤ Phi (c + k) n :=
  mul_phi_le (h.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (one_le_rt n)))) c

theorem phi_add_const {C k : ℕ} (h : C + 1 ≤ 2 ^ k) (c n : ℕ) : Phi c n + C ≤ Phi (c + k) n := by
  refine le_trans ?_ (const_mul_phi h c n)
  have := Nat.mul_le_mul_left C (one_le_phi c n)
  rw [Nat.add_mul]; omega

theorem lg_pow_le (n e : ℕ) : lg n ^ e ≤ 2 ^ (e * lg (lg n)) := by
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (by have := lt_two_pow_lg (lg n); omega) e

/-- **Polylogarithms are absorbed.** -/
theorem lg_pow_mul_phi (k c n : ℕ) : lg n ^ k * Phi c n ≤ Phi (c + 4 * k) n := by
  refine mul_phi_le ((lg_pow_le n k).trans (Nat.pow_le_pow_right (by norm_num) ?_)) c
  calc k * lg (lg n) ≤ k * (4 * rt n) := Nat.mul_le_mul_left _ (lg_lg_le_rt n)
    _ = _ := by ring

/-- The same as an existence statement. -/
theorem polylog_absorbed (k c : ℕ) : ∃ c', ∀ n, lg n ^ k * Phi c n ≤ Phi c' n := ⟨_, lg_pow_mul_phi k c⟩

/-- **A polylogarithm for every level** of a tree of height `h ≤ d √(lg n / lg (lg n))`. -/
theorem lg_pow_height {n d h : ℕ} (hh : h * h * lg (lg n) ≤ d * d * lg n) (k : ℕ) : lg n ^ (k * h) ≤ Phi (2 * d * k) n := by
  refine (lg_pow_le n _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  calc k * h * lg (lg n) = k * (h * lg (lg n)) := by ring
    _ ≤ k * (2 * d * rt n) := Nat.mul_le_mul_left _ (height_mul_le hh)
    _ = 2 * d * k * rt n := by ring

/-- `lg` of a polynomially larger number. -/
theorem lg_poly {m n k : ℕ} (hk : 1 ≤ k) (h : m + 2 ≤ (n + 2) ^ k) : lg m ≤ k * lg n := by
  refine lg_le_of_lt (h.trans_lt ?_)
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_lt_pow_left (lt_two_pow_lg n) (by omega)

theorem mul_le_pow {k y : ℕ} (hk : 1 ≤ k) (hy : 2 ≤ y) : k * y ≤ y ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hy j)))

/-- **A polynomially larger argument.** -/
theorem phi_poly {m n k : ℕ} (hk : 1 ≤ k) (h : m + 2 ≤ (n + 2) ^ k) (c : ℕ) : Phi c m ≤ Phi (c * (2 * k)) n := by
  have h1 := lg_poly hk h
  have h2 : lg (lg m) ≤ k * lg (lg n) := by
    refine lg_poly hk ?_
    calc lg m + 2 ≤ k * lg n + k * 2 := by omega
      _ = k * (lg n + 2) := by ring
      _ ≤ _ := mul_le_pow hk (by omega)
  have h3 : rt m ≤ 2 * k * rt n := by
    refine le_rt ((Nat.sqrt_le _).trans ?_)
    calc _ ≤ k * lg n * (k * lg (lg n)) := Nat.mul_le_mul h1 h2
      _ = _ := by ring
  refine Nat.pow_le_pow_right (by norm_num) ?_
  calc c * rt m ≤ c * (2 * k * rt n) := Nat.mul_le_mul_left _ h3
    _ = c * (2 * k) * rt n := by ring

end RangeLIS.Corridor
