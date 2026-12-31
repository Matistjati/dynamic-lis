module

public import RangeLIS.PivotAlgRateDefs

/-!
# Range LIS with both operations below `√n`: the scales, in natural numbers

`R = side n` is the least power of two, at least 2, with `n ≤ N`, where `N = R ^ 9`. **The exponents are chosen here**, as notations (some other files repeat a power such as `R ^ 5` in a lemma): `T⟮R⟯` is `R ^ 4` for Lean, not a
definition, so `ring`, `omega` and `rw` see the power. (`ScaleReal.lean` and the final statements have the exponents of `n`.) `open scoped Scale` makes them visible.

| | | |
|---|---|---|
| `T⟮R⟯` | `R ^ 4` | cutoff and scale of a small piece; price of an update and of a query |
| `T⟮R⟯ ^ 2` | | cutoff of the outer partition; width of a column piece |
| `W⟮R⟯` | `R ^ 6` | scale of the outer partition |
| `D⟮R⟯` | `R ^ 3` | phases between two captures |
| `E⟮R⟯` | `R ^ 5` | phases of an epoch |
| `N⟮R⟯` | `R ^ 9` | bound for `n` |
| `M⟮R⟯` | `R ^ 3` | marks of an outer layer, `N / W` |
| `I⟮R⟯` | `R ^ 2` | marks inside one main piece, `M / R` |

* `sideS`: the counted program, by doubling. **`side_spec`**: `2 ≤ R`, `n ≤ N ≤ 2 ^ 9 n`. `side_least`.

Powers of `n`: `ScaleReal.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Scale

open Steps
open PivotAlg (lg)

/-! ### The exponents -/

scoped notation "eT" => 4
scoped notation "eW" => 6
scoped notation "eD" => 3
scoped notation "eE" => 5
scoped notation "eN" => 9
scoped notation "eM" => 3

scoped notation "T⟮" R "⟯" => R ^ eT
scoped notation "W⟮" R "⟯" => R ^ eW
scoped notation "D⟮" R "⟯" => R ^ eD
scoped notation "E⟮" R "⟯" => R ^ eE
scoped notation "N⟮" R "⟯" => R ^ eN
scoped notation "M⟮" R "⟯" => R ^ eM

def powT (R : ℕ) : ℕ := let b := R * R; b * b
def powE (R : ℕ) : ℕ := powT R * R
/-- By six multiplications. -/
def powN (R : ℕ) : ℕ := powT R * powE R

theorem powT_eq (R : ℕ) : powT R = T⟮R⟯ := by unfold powT; ring
theorem powE_eq (R : ℕ) : powE R = E⟮R⟯ := by unfold powE powT; ring
theorem powN_eq (R : ℕ) : powN R = N⟮R⟯ := by unfold powN powE powT; ring

/-! ### The side -/

/-- **`R`**: the least power of two, at least 2, with `n ≤ N⟮R⟯`. -/
def side (n : ℕ) : ℕ := 2 ^ max 1 (Nat.clog (2 ^ eN) n)

/-- Double `R` until `n ≤ N⟮R⟯`; the first argument is fuel. -/
def doubleS (n : ℕ) : ℕ → ℕ → Steps ℕ
  | 0, R => do tick; return R
  | f + 1, R => do
    tick
    if n ≤ powN R then return R else doubleS n f (2 * R)

/-- **The side by doubling**, for `k` with `n ≤ 2 ^ k`. -/
def sideS (k n : ℕ) : Steps ℕ := doubleS n k 2

theorem le_pow_side (n : ℕ) : n ≤ N⟮side n⟯ := by
  have h := Nat.le_pow_clog (b := 2 ^ eN) (by norm_num) n
  refine h.trans ?_
  rw [side, ← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (le_max_right _ _))

theorem two_le_side (n : ℕ) : 2 ≤ side n := by
  calc 2 = 2 ^ 1 := rfl
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)

/-- No smaller power of two will do. -/
theorem side_least {n k : ℕ} (hk : 1 ≤ k) (h : n ≤ N⟮2 ^ k⟯) : side n ≤ 2 ^ k := by
  refine Nat.pow_le_pow_right (by norm_num) (max_le hk (Nat.clog_le_of_le_pow ?_))
  rwa [← pow_mul, Nat.mul_comm, pow_mul]

theorem pow_side_le {n : ℕ} (hn : 1 ≤ n) : N⟮side n⟯ ≤ 2 ^ eN * n := by
  rcases Nat.lt_or_ge 1 (max 1 (Nat.clog (2 ^ eN) n)) with h | h
  · obtain ⟨k, hk⟩ : ∃ k, max 1 (Nat.clog (2 ^ eN) n) = k + 1 := ⟨_, (Nat.sub_add_cancel h.le).symm⟩
    have hlt : ¬ n ≤ (2 ^ eN) ^ k := fun hh => by
      have := Nat.clog_le_of_le_pow hh
      omega
    rw [side, hk, ← pow_mul, show (k + 1) * eN = eN + eN * k by ring, pow_add, pow_mul]
    exact Nat.mul_le_mul_left _ (not_le.1 hlt).le
  · rw [side, le_antisymm h (le_max_left _ _), pow_one]
    exact Nat.le_mul_of_pos_right _ hn

/-- **The side.** -/
theorem side_spec {n : ℕ} (hn : 1 ≤ n) : 2 ≤ side n ∧ n ≤ N⟮side n⟯ ∧ N⟮side n⟯ ≤ 2 ^ eN * n :=
  ⟨two_le_side n, le_pow_side n, pow_side_le hn⟩

theorem doubleS_spec (n : ℕ) : ∀ f k, 1 ≤ k → k ≤ max 1 (Nat.clog (2 ^ eN) n) → Nat.clog (2 ^ eN) n ≤ k + f →
    (doubleS n f (2 ^ k)).val = side n ∧ (doubleS n f (2 ^ k)).cost ≤ f + 1
  | 0, k, h1, h2, h3 => ⟨by simp only [doubleS, val_bind, val_pure, side]; congr 1; omega, le_rfl⟩
  | f + 1, k, h1, h2, h3 => by
    simp only [doubleS, powN_eq, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    split_ifs with h
    · exact ⟨le_antisymm (Nat.pow_le_pow_right (by norm_num) h2) (side_least h1 h), by omega⟩
    · have hk : k < Nat.clog (2 ^ eN) n := by
        by_contra hc
        refine h ((Nat.le_pow_clog (b := 2 ^ eN) (by norm_num) n).trans ?_)
        rw [← pow_mul, ← pow_mul, Nat.mul_comm k]
        exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (not_lt.1 hc))
      obtain ⟨a, b⟩ := doubleS_spec n f (k + 1) (by omega) (by omega) (by omega)
      rw [pow_succ, Nat.mul_comm] at a b
      exact ⟨a, by omega⟩

/-- **The program**, with `lg n = ⌊log₂ (n + 2)⌋ + 1` rounds. -/
theorem sideS_spec (n : ℕ) : (sideS (lg n) n).val = side n ∧ (sideS (lg n) n).cost ≤ lg n + 1 := by
  refine doubleS_spec n (lg n) 1 le_rfl (le_max_left _ _) ?_
  have h : n + 2 < 2 ^ lg n := Nat.lt_pow_succ_log_self (by norm_num) _
  have : Nat.clog (2 ^ eN) n ≤ lg n := Nat.clog_le_of_le_pow (by
    calc n ≤ 2 ^ lg n := by omega
      _ ≤ _ := Nat.pow_le_pow_left (by norm_num) _)
  omega

/-! ### Between the scales -/

variable {R n : ℕ}

theorem mono (hR : 2 ≤ R) {i j : ℕ} (h : i ≤ j) : R ^ i ≤ R ^ j := Nat.pow_le_pow_right (by omega) h

/-- An epoch has not more phases than the outer scale, so every outer term sees at most `W` of them. -/
theorem E_le_W (hR : 2 ≤ R) : E⟮R⟯ ≤ W⟮R⟯ := mono hR (by norm_num)

/-- Between two captures a piece younger than `T / 2` stays younger than `T`. -/
theorem two_D_le_T (hR : 2 ≤ R) : 2 * D⟮R⟯ ≤ T⟮R⟯ := by
  calc 2 * D⟮R⟯ ≤ R * D⟮R⟯ := Nat.mul_le_mul_right _ hR
    _ = _ := by ring

theorem half_T (hR : 2 ≤ R) (he : Even R) : 2 * (T⟮R⟯ / 2) = T⟮R⟯ ∧ D⟮R⟯ ≤ T⟮R⟯ / 2 := by
  have h : 2 ∣ T⟮R⟯ := (even_iff_two_dvd.1 he).trans (dvd_pow_self R (by norm_num))
  have := two_D_le_T hR
  exact ⟨Nat.mul_div_cancel' h, by omega⟩

theorem even_side (n : ℕ) : Even (side n) := (even_two.pow_of_ne_zero (by omega : max 1 (Nat.clog (2 ^ eN) n) ≠ 0))

/-- A leaf of the outer partition stays small enough for a small piece. -/
theorem leaf_size (hR : 2 ≤ R) {m k : ℕ} (hm : m ≤ T⟮R⟯ ^ 2) (hk : k ≤ E⟮R⟯) : m + k ≤ 2 * T⟮R⟯ ^ 2 := by
  have : E⟮R⟯ ≤ T⟮R⟯ ^ 2 := by rw [← pow_mul]; exact mono hR (by norm_num)
  omega

/-! ### How many -/

/-- The pieces of `T ^ 2` columns across the grid. -/
theorem pieces (hR : 2 ≤ R) (hn : n ≤ N⟮R⟯) {X : ℕ} (hX : X ≤ 24 * n) : X / T⟮R⟯ ^ 2 + 1 ≤ 25 * R := by
  have : X / T⟮R⟯ ^ 2 ≤ 24 * R := by
    refine Nat.div_le_of_le_mul ?_
    calc X ≤ 24 * N⟮R⟯ := hX.trans (Nat.mul_le_mul_left _ hn)
      _ = _ := by ring
  omega

/-- The splits of the outer partition (`splits_le` in `PartTree.lean`, cutoff `T ^ 2`). -/
theorem splits (hR : 2 ≤ R) (hn : n ≤ N⟮R⟯) {s k m : ℕ} (h : T⟮R⟯ ^ 2 * s ≤ k * m) (hm : m ≤ n) : s ≤ k * R := by
  have p : 0 < T⟮R⟯ ^ 2 := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ p
  calc _ ≤ k * m := h
    _ ≤ k * N⟮R⟯ := Nat.mul_le_mul_left _ (hm.trans hn)
    _ = _ := by ring

/-- The marks of an outer layer (`layer_width` in `CertLayer.lean`, scale `W`). -/
theorem marks (hR : 2 ≤ R) (hn : n ≤ N⟮R⟯) {r m : ℕ} (h : r * W⟮R⟯ ≤ m) (hm : m ≤ n) : r ≤ M⟮R⟯ := by
  have p : 0 < W⟮R⟯ := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ p
  calc _ ≤ N⟮R⟯ := h.trans (hm.trans hn)
    _ = _ := by ring

/-! ### Small against large -/

/-- A leaf, a high and a low term: their pieces and a capture are not more than `R W`. -/
theorem below_capture (hR : 2 ≤ R) : T⟮R⟯ ≤ R * W⟮R⟯ ∧ M⟮R⟯ * T⟮R⟯ ≤ R * W⟮R⟯ ∧ R * T⟮R⟯ ≤ R * W⟮R⟯ := by
  rw [← pow_succ', ← pow_succ', ← pow_add]
  exact ⟨mono hR (by norm_num), mono hR (by norm_num), mono hR (by norm_num)⟩

/-- The first captures of all outer terms. -/
theorem first_captures (hR : 2 ≤ R) : R * (R * W⟮R⟯) ≤ N⟮R⟯ := by
  rw [← pow_succ', ← pow_succ']
  exact mono hR (by norm_num)

/-- `T` against the number of marks and of pieces. `R * 8 ≤ T`. -/
theorem below_T (hR : 2 ≤ R) : R ≤ M⟮R⟯ ∧ M⟮R⟯ ≤ T⟮R⟯ ∧ R * 8 ≤ T⟮R⟯ ∧ 16 ≤ T⟮R⟯ := by
  refine ⟨Nat.le_self_pow (by norm_num) R, mono hR (by norm_num), ?_, ?_⟩
  · calc R * 8 ≤ R * R ^ 3 := Nat.mul_le_mul_left _ ((show (8 : ℕ) = 2 ^ 3 by norm_num) ▸ Nat.pow_le_pow_left hR 3)
      _ = _ := by ring
  · exact (show (16 : ℕ) = 2 ^ 4 by norm_num) ▸ (Nat.pow_le_pow_left hR 4)

theorem T_le_N (hR : 2 ≤ R) : T⟮R⟯ ≤ N⟮R⟯ ∧ E⟮R⟯ ≤ N⟮R⟯ ∧ T⟮R⟯ ^ 2 ≤ N⟮R⟯ := by
  rw [← pow_mul]
  exact ⟨mono hR (by norm_num), mono hR (by norm_num), mono hR (by norm_num)⟩

end RangeLIS.BelowHalf.Scale
