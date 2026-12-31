module

public import RangeLIS.BelowHalf.PartBuild
public import RangeLIS.BelowHalf.ScaleNat

/-!
# Range LIS with both operations below `√n`: the sums over the terms of the outer partition

`L = lg n`, `R` any side with `2 ≤ R` and `n ≤ N`. One unit is `K L ^ e`. All factors are powers of 2 and of `L`; they are far from sharp.

* `node_le`, `cost_le`: a node of the partition has at most `2 ^ 18 L ^ 2` terms.
* `terms_le`: the outer partition has at most `2 ^ 20 L ^ 3 R` terms.
* **`open_sum`**: an epoch costs at most `(K + 1) 2 ^ 26 L ^ (e + 3) N`, if a term of `m` points costs a unit times `m + R · W`.
* **`push_sum`**, `ask_sum`: a phase at all terms that see it, a query at its term: at most `(K + 1) 2 ^ 23 L ^ (e + 3) T`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Account

open scoped Scale
open PivotAlg (lg)

variable {n R K e : ℕ}

theorem two_le_lg (n : ℕ) : 2 ≤ lg n := by
  have : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  unfold lg; omega

theorem node_le (n : ℕ) : perNode 256 n ≤ 2 ^ 18 * lg n ^ 2 := by
  have h := two_le_lg n
  have e : DynLIS.CubeOuter.lg n = lg n := rfl
  unfold perNode
  rw [e]
  nlinarith

theorem cost_le (n : ℕ) : nodeCost 256 n ≤ 2 ^ 22 * lg n ^ 2 := by
  have h := two_le_lg n
  have q := node_le n
  have e : DynLIS.CubeOuter.lg n = lg n := rfl
  unfold nodeCost
  rw [e]
  nlinarith

/-- The heights `0 … 2 n`. -/
theorem heights_lt (n : ℕ) : (2 * n : ℤ) - 0 < 2 ^ (lg n + 1) := by
  have h : n + 2 < 2 ^ lg n := Nat.lt_pow_succ_log_self (by norm_num) _
  have h' : (n : ℤ) + 2 < 2 ^ lg n := by exact_mod_cast h
  rw [pow_succ]; omega

theorem splits_le (hR : 2 ≤ R) (hn : n ≤ N⟮R⟯) {s m : ℕ} (hm : m ≤ n) (h : T⟮R⟯ ^ 2 * s ≤ (lg n + 1) * m) : s ≤ 2 * lg n * R := by
  have := Scale.splits hR hn h hm
  exact this.trans (Nat.mul_le_mul_right _ (by have := two_le_lg n; omega))

theorem terms_le {s N : ℕ} (hR : 2 ≤ R) (hs : s ≤ 2 * lg n * R) (h : N ≤ (perNode 256 n + 1) * s + 1) : N ≤ 2 ^ 21 * (lg n ^ 3 * R) := by
  have q := node_le n
  have h1 : 1 ≤ lg n ^ 2 := Nat.one_le_pow _ _ (by have := two_le_lg n; omega)
  have h3 : 1 ≤ lg n ^ 3 * R := Nat.mul_pos (Nat.pow_pos (by have := two_le_lg n; omega)) (by omega)
  have a : (perNode 256 n + 1) * s ≤ 2 ^ 20 * (lg n ^ 3 * R) := by
    calc _ ≤ (2 ^ 19 * lg n ^ 2) * (2 * lg n * R) := Nat.mul_le_mul (by omega) hs
      _ = _ := by ring
  omega

/-- **An epoch.** `s` splits, `N` terms, `mass` points in all terms together; the summands are the parts of the program `epochOps.opn` (`FrameEpoch.lean`). -/
theorem open_sum {s N m mass : ℕ} (hR : 2 ≤ R) (hn : n ≤ N⟮R⟯) (hm : m ≤ n) (hs : s ≤ 2 * lg n * R) (hN : N ≤ (perNode 256 n + 1) * s + 1)
    (hM : mass ≤ perNode 256 n * (lg n + 1 + 1) * m) :
    1 + nodeCost 256 n * (2 * s + 1 + (lg n + 1 + 1) * m) + (N + 2 * s) + (K * lg n ^ e * (mass + N * (R * W⟮R⟯)) + N + 1) + (N + 1) ≤
      (K + 1) * 2 ^ 26 * lg n ^ (e + 3) * N⟮R⟯ := by
  have L2 := two_le_lg n
  have t := terms_le hR hs hN
  have q := node_le n
  have q' := cost_le n
  generalize lg n = L at *
  set A := L ^ 3 * N⟮R⟯ with hA
  have r1 : R ≤ N⟮R⟯ := Nat.le_self_pow (by norm_num) R
  have r2 : R * (R * W⟮R⟯) ≤ N⟮R⟯ := Scale.first_captures hR
  have rp : 0 < N⟮R⟯ := Nat.pow_pos (by omega)
  have mR : m ≤ N⟮R⟯ := hm.trans hn
  have LA : L * N⟮R⟯ ≤ A := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) L)
  have A1 : 1 ≤ A := Nat.mul_pos (Nat.pow_pos (by omega)) rp
  have s1 : s ≤ 2 * (L * N⟮R⟯) := hs.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ r1))
  have N1 : N ≤ 2 ^ 21 * A := t.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ r1))
  have b1 : nodeCost 256 n * (2 * s + 1 + (L + 1 + 1) * m) ≤ 2 ^ 25 * A := by
    have h1 : 1 ≤ L * N⟮R⟯ := Nat.mul_pos (by omega) rp
    have h2 : (L + 1 + 1) * m ≤ 2 * (L * N⟮R⟯) := by
      calc _ ≤ (2 * L) * N⟮R⟯ := Nat.mul_le_mul (by omega) mR
        _ = _ := by ring
    calc _ ≤ (2 ^ 22 * L ^ 2) * (7 * (L * N⟮R⟯)) := Nat.mul_le_mul q' (by omega)
      _ = 2 ^ 22 * 7 * A := by rw [hA]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)
  have b2 : mass + N * (R * W⟮R⟯) ≤ 2 ^ 22 * A := by
    have h1 : mass ≤ 2 ^ 19 * A := by
      calc _ ≤ (2 ^ 18 * L ^ 2) * (2 * L) * N⟮R⟯ := hM.trans (Nat.mul_le_mul (Nat.mul_le_mul q (by omega)) mR)
        _ = _ := by rw [hA]; ring
    have h2 : N * (R * W⟮R⟯) ≤ 2 ^ 21 * A := by
      calc _ ≤ 2 ^ 21 * (L ^ 3 * R) * (R * W⟮R⟯) := Nat.mul_le_mul_right _ t
        _ = 2 ^ 21 * (L ^ 3 * (R * (R * W⟮R⟯))) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ r2)
    omega
  have p1 : 1 ≤ L ^ e := Nat.one_le_pow _ _ (by omega)
  have b3 := Nat.mul_le_mul_left (K * L ^ e) b2
  have b4 : A ≤ L ^ e * A := Nat.le_mul_of_pos_left _ p1
  have e1 : (K + 1) * 2 ^ 26 * L ^ (e + 3) * N⟮R⟯ = 2 ^ 26 * (K * L ^ e * A) + 2 ^ 26 * (L ^ e * A) := by rw [hA, pow_add]; ring
  have e2 : K * L ^ e * (2 ^ 22 * A) = 2 ^ 22 * (K * L ^ e * A) := by ring
  rw [e2] at b3
  rw [e1]
  omega

/-- The steps to find the terms of a height. -/
theorem find_le (n : ℕ) : 2 * (perNode 256 n + 1) * (lg n + 1) + 3 ≤ 2 ^ 21 * lg n ^ 3 ∧ perNode 256 n * (lg n + 1) + 1 ≤ 2 ^ 20 * lg n ^ 3 := by
  have L2 := two_le_lg n
  have q := node_le n
  generalize lg n = L at *
  have h1 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (by omega)
  have a : (perNode 256 n + 1) * (L + 1) ≤ 2 ^ 19 * L ^ 3 + 2 ^ 18 * L ^ 3 := by
    calc _ ≤ (2 ^ 18 * L ^ 2 + 2 ^ 17 * L ^ 2) * (2 * L) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have b : 2 * (perNode 256 n + 1) * (L + 1) = 2 * ((perNode 256 n + 1) * (L + 1)) := by ring
  have c : perNode 256 n * (L + 1) ≤ (perNode 256 n + 1) * (L + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  rw [b]
  omega

/-- **A phase** at the `N` terms that see its point. -/
theorem push_sum {N : ℕ} (hR : 2 ≤ R) (hN : N ≤ perNode 256 n * (lg n + 1) + 1) :
    1 + (2 * (perNode 256 n + 1) * (lg n + 1) + 3) + (N * (K * lg n ^ e * T⟮R⟯ + 2) + 1) ≤ (K + 1) * 2 ^ 23 * lg n ^ (e + 3) * T⟮R⟯ := by
  obtain ⟨f1, f2⟩ := find_le n
  have L2 := two_le_lg n
  have hN' := hN.trans f2
  generalize 2 * (perNode 256 n + 1) * (lg n + 1) + 3 = F at *
  generalize lg n = L at *
  set A := L ^ 3 * T⟮R⟯ with hA
  have r1 : 1 ≤ T⟮R⟯ := Nat.one_le_pow _ _ (by omega)
  have LA : L ^ 3 ≤ A := Nat.le_mul_of_pos_right _ r1
  have h3 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (by omega)
  have p1 : 1 ≤ L ^ e := Nat.one_le_pow _ _ (by omega)
  have b : N * (K * L ^ e * T⟮R⟯ + 2) ≤ 2 ^ 20 * (K * L ^ e * A) + 2 ^ 21 * L ^ 3 := by
    calc _ ≤ 2 ^ 20 * L ^ 3 * (K * L ^ e * T⟮R⟯ + 2) := Nat.mul_le_mul_right _ hN'
      _ = _ := by rw [hA]; ring
  have b4 : A ≤ L ^ e * A := Nat.le_mul_of_pos_left _ p1
  have e1 : (K + 1) * 2 ^ 23 * L ^ (e + 3) * T⟮R⟯ = 2 ^ 23 * (K * L ^ e * A) + 2 ^ 23 * (L ^ e * A) := by rw [hA, pow_add]; ring
  rw [e1]
  omega

/-- **A query** at the term of its pair. -/
theorem ask_sum (hR : 2 ≤ R) : 1 + (2 * (perNode 256 n + 1) * (lg n + 1) + 3) + K * lg n ^ e * T⟮R⟯ ≤ (K + 1) * 2 ^ 23 * lg n ^ (e + 3) * T⟮R⟯ := by
  have h := push_sum (n := n) (R := R) (K := K) (e := e) (N := 1) hR (Nat.le_add_left _ _)
  omega

/-- **The deposit of a phase is enough** for its own steps, and after `E` phases for the next epoch with the list of its points. -/
theorem deposit {X : ℕ} (hR : 2 ≤ R) (hn : n ≤ N⟮R⟯) (hX : X ≤ 12 * n) (h1 : 1 ≤ n) :
    E⟮R⟯ * ((K + 1) * 2 ^ 23 * lg n ^ (e + 3) * T⟮R⟯) + (X + 1 + (K + 1) * 2 ^ 26 * lg n ^ (e + 3) * N⟮R⟯) ≤ E⟮R⟯ * ((K + 1) * 2 ^ 28 * lg n ^ (e + 3) * T⟮R⟯) := by
  have p1 : 1 ≤ lg n ^ (e + 3) := Nat.one_le_pow _ _ (by have := two_le_lg n; omega)
  set A := (K + 1) * lg n ^ (e + 3) * N⟮R⟯ with hA
  have a : N⟮R⟯ ≤ A := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos K) p1)
  have e1 : E⟮R⟯ * ((K + 1) * 2 ^ 23 * lg n ^ (e + 3) * T⟮R⟯) = 2 ^ 23 * A := by rw [hA]; ring
  have e2 : (K + 1) * 2 ^ 26 * lg n ^ (e + 3) * N⟮R⟯ = 2 ^ 26 * A := by rw [hA]; ring
  have e3 : E⟮R⟯ * ((K + 1) * 2 ^ 28 * lg n ^ (e + 3) * T⟮R⟯) = 2 ^ 28 * A := by rw [hA]; ring
  rw [e1, e2, e3]
  omega

end RangeLIS.BelowHalf.Account
