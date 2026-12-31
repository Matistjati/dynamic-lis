import RangeLIS.Machine.CubeTypes

/-!
# The parameters of `cubeSpace` and the table of ranks, as programs

The headline theorem takes `T = side (n + 3)`, `M = T²`, `R = repetitions (n + 3) q` and the table `ranks T M words` as given. A program has to compute them.

* `sideS n` finds `side n`, the integer cube root of `n` plus 1, but at least 5, by counting up: at most `n + 2` steps (`sideS_val`, `sideS_cost`).
* `repOf`, `widthOf` are `repetitions` and `Shared.width` written with the operations that the machine has (`repOf_eq`, `widthOf_eq`).
* `prepS q a` returns `(T, R)` for the array `a` of `n` cells, in at most `2 n + 8` steps (`prepS_val`, `prepS_cost`).
* `ofWords words T M R` is the table of ranks that the random words `words 0, words 1, …` give (`ofWords_eq`: it is `ranks T M`). The machine keeps no table: an
  entry is read from the tape and reduced when it is asked for, in `O(L)` steps, which is a constant number of steps of a counted program (`tape_cert`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps V DirectLIS
open DynLIS.CubeOuter (side)

/-! ### The programs -/

/-- `t` is the largest number found so far with `t³ ≤ n`. -/
def sideGo (n : ℕ) : ℕ → ℕ → Steps ℕ
  | 0, t => do tick; return t
  | f + 1, t => do
    tick
    if (t + 1) * (t + 1) * (t + 1) ≤ n then sideGo n f (t + 1) else return t

def sideS (n : ℕ) : Steps ℕ := do
  tick
  let t ← sideGo n n 0
  return max 5 (t + 1)

def repOf (n q : ℕ) : ℕ := 32 * ((Nat.log 2 n + 1) * q)

/-- `2 ^ Nat.clog 2 x` for `x ≥ 2`. -/
def ceilPow (x : ℕ) : ℕ := Hand.pow2 (Nat.log 2 (x - 1) + 1)

def widthOf (T M : ℕ) : ℕ := Nat.log 2 (800 * (T * Hand.pow2 (Nat.log 2 M)) - 1) + 1

def prepS (q : ℕ) (a : _root_.RangeLIS.Arr) : Steps (ℕ × ℕ) := do
  let N ← lenL a
  let T ← sideS (N + 3)
  return (T, repOf (N + 3) q)

/-- The rank for windows of scale `k` that the random word `z` gives. -/
def rankOf (T k z : ℕ) : ℕ := z % ceilPow (800 * (T * Hand.pow2 k)) + 1

/-- The table of ranks from the words `words 0, words 1, …`. -/
def ofWords (words : ℕ → ℕ) (T M R : ℕ) : Tape (Shared.Scale M) R := fun k r => rankOf T k (words r)

/-! ### What they compute -/

theorem sideGo_spec (n : ℕ) : ∀ f t : ℕ, t ^ 3 ≤ n → n ≤ t + f → (sideGo n f t).val = Nat.findGreatest (fun t => t ^ 3 ≤ n) n ∧
    (sideGo n f t).cost + t ≤ Nat.findGreatest (fun t => t ^ 3 ≤ n) n + 1
  | 0, t, h, le => by
    have h1 : t ≤ n := (Nat.le_self_pow (by norm_num) t).trans h
    have e : t = n := by omega
    have : Nat.findGreatest (fun t => t ^ 3 ≤ n) n = t :=
      le_antisymm ((Nat.findGreatest_le n).trans e.ge) (Nat.le_findGreatest h1 h)
    refine ⟨this.symm, ?_⟩
    rw [this]
    change 1 + 0 + t ≤ t + 1
    omega
  | f + 1, t, h, le => by
    have e : (t + 1) * (t + 1) * (t + 1) = (t + 1) ^ 3 := by ring
    have h1 : t ≤ n := (Nat.le_self_pow (by norm_num) t).trans h
    by_cases c : (t + 1) * (t + 1) * (t + 1) ≤ n
    · obtain ⟨i1, i2⟩ := sideGo_spec n f (t + 1) (e ▸ c) (by omega)
      simp only [sideGo, val_bind, cost_bind, cost_tick, c, ite_true, i1, true_and]
      omega
    · have : Nat.findGreatest (fun t => t ^ 3 ≤ n) n = t := by
        refine le_antisymm (Nat.le_of_not_lt fun lt => c ?_) (Nat.le_findGreatest h1 h)
        have g := Nat.findGreatest_spec (P := fun t => t ^ 3 ≤ n) h1 h
        rw [e]; exact (Nat.pow_le_pow_left lt 3).trans g
      simp only [sideGo, val_bind, cost_bind, cost_tick, c, ite_false, val_pure, cost_pure, this, true_and]
      omega

theorem sideS_val (n : ℕ) : (sideS n).val = side n := by
  obtain ⟨h, _⟩ := sideGo_spec n n 0 (by simp) (by omega)
  simp only [sideS, val_bind, val_pure, h]; rfl

theorem sideS_cost (n : ℕ) : (sideS n).cost ≤ n + 2 := by
  obtain ⟨_, h⟩ := sideGo_spec n n 0 (by simp) (by omega)
  have := Nat.findGreatest_le (P := fun t => t ^ 3 ≤ n) n
  simp only [sideS, cost_bind, cost_tick, cost_pure]; omega

theorem repOf_eq (n q : ℕ) : repOf n q = repetitions n q := rfl

theorem log_pred {x : ℕ} (h : 2 ≤ x) : Nat.log 2 (x - 1) + 1 = Nat.clog 2 x := by
  refine le_antisymm ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 ?_) ((Nat.clog_le_iff_le_pow (by norm_num)).2 ?_)
  · have := Nat.pow_log_le_self 2 (show x - 1 ≠ 0 by omega); omega
  · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (x - 1); rw [Nat.succ_eq_add_one] at this; omega

theorem ceilPow_eq {x : ℕ} (h : 2 ≤ x) : ceilPow x = 2 ^ Nat.clog 2 x := by rw [← log_pred h]; rfl

theorem two_le_width {T : ℕ} (h : 1 ≤ T) (k : ℕ) : 2 ≤ 800 * (T * 2 ^ k) := by
  have := Nat.mul_le_mul h (Nat.one_le_two_pow (n := k)); omega

theorem widthOf_eq {T : ℕ} (h : 1 ≤ T) (M : ℕ) : widthOf T M = Shared.width T M := log_pred (two_le_width h _)

theorem prepS_val (q : ℕ) (a : _root_.RangeLIS.Arr) : (prepS q a).val = (side (a.length + 3), repetitions (a.length + 3) q) := by
  simp only [prepS, val_bind, val_pure, val_lenL, sideS_val, repOf_eq]

theorem prepS_cost (q : ℕ) (a : _root_.RangeLIS.Arr) : (prepS q a).cost ≤ 2 * a.length + 8 := by
  have := sideS_cost (a.length + 3)
  simp only [prepS, cost_bind, cost_pure, val_lenL, cost_lenL]; omega

/-- The table is that of the headline theorem. -/
theorem ofWords_eq {T M R w : ℕ} (h : 1 ≤ T) {words : ℕ → ℕ} {ws : Fin R → Fin (2 ^ w)} (e : ∀ r : Fin R, words r = ws r) :
    ofWords words T M R = DynLIS.Headline.ranks T M ws := by
  funext k r
  unfold ofWords rankOf DynLIS.Headline.ranks
  rw [show Hand.pow2 (k : ℕ) = 2 ^ (k : ℕ) from rfl, ceilPow_eq (two_le_width h _), e]

end RangeLIS.Machine

auto RangeLIS.Machine.sideS
auto RangeLIS.Machine.repOf
auto RangeLIS.Machine.widthOf
auto RangeLIS.Machine.prepS
auto RangeLIS.Machine.rankOf
