module

public import RangeLIS.LowerWhole.MasksBundle

/-!
# Worst-case cost for the masked simulations

Changing the readout of `lenProg` leaves its budgets, scripts and costs unchanged.
There are logarithmically many trials, cutoffs and voters.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Masks
open Voting

def sims (n : ℕ) := Fintype.card (Trial n) * (2 * half n)

theorem sims_pos (n : ℕ) : 1 ≤ sims n := by
  rw [sims, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  unfold half copiesHalf
  change 0 < _
  positivity

theorem sims_le {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    (sims n : ℝ) ≤ (72 * (96 + 8 / (σ / 3))) ^ 3 * (n : ℝ) ^ σ := by
  have hn4 : n ≤ 48 * n ^ 4 :=
    (Nat.le_self_pow (by decide : 4 ≠ 0) n).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hl := Nat.log_mono_right (b := 2) hn4
  have hh : bits n + 1 ≤ copiesHalf n := by unfold bits copiesHalf; omega
  have hs : sims n ≤ (2 * copiesHalf n) ^ 3 := by
    simp only [sims, Trial, Fintype.card_prod, Fintype.card_fin, half]
    calc
      _ ≤ copiesHalf n * copiesHalf n * (2 * (3 * copiesHalf n)) := by gcongr
      _ = 6 * (copiesHalf n) ^ 3 := by ring
      _ ≤ 8 * (copiesHalf n) ^ 3 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc (sims n : ℝ) ≤ (2 * (copiesHalf n : ℝ)) ^ 3 := by exact_mod_cast hs
    _ ≤ (72 * (96 + 8 / (σ / 3)) * (n : ℝ) ^ (σ / 3)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (copies_le (by positivity) n hn) _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hn0.le, show σ / 3 * ((3 : ℕ) : ℝ) = σ by norm_num]

variable {cP : ℕ} {KP cU a b : ℚ}

theorem one_budget (kb n N A R : ℕ) (hN : 1 ≤ N) (hp : 0 ≤ KP)
    (hu : 0 ≤ cU) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((budPreQ cP KP N + (budPreQ cP KP N + budRunQ cU a b n N A R) +
      kb * (N + 1) ^ 2 + kb * (n * (A + R + 1)) : ℕ) : ℝ) ≤
      (48 * KP + 48 * cU + 3 + kb) * tileCost cP a b n N A R := by
  have he := budPreQ_le (cP := cP) hp N
  have hr := budRunQ_le hu ha hb n N A R
  let C := tileCost cP a b n N A R
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hu' : (0 : ℝ) ≤ cU := by exact_mod_cast hu
  have hpow (d : ℚ) (hd : 0 ≤ d) (k : ℕ) :
      ((N : ℝ) + n * k) * ((cU : ℝ) * ((N : ℝ) ^ (d : ℝ) + 1)) ≤
        2 * cU * (((N : ℝ) + n * k) * (N : ℝ) ^ (d : ℝ)) := by
    have := Real.one_le_rpow hN' (show (0 : ℝ) ≤ d by exact_mod_cast hd)
    linarith [mul_le_mul_of_nonneg_left this
      (by positivity : 0 ≤ ((N : ℝ) + n * k) * (cU : ℝ))]
  have h1 : (N : ℝ) ^ (cP : ℝ) ≤ C := by
    unfold C tileCost
    repeat' refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact le_rfl
  have h2 : ((N : ℝ) + 1) ^ 2 + n * ((A : ℝ) + R + 1) ≤ C := by
    unfold C tileCost
    have : 0 ≤ (N : ℝ) ^ (cP : ℝ) := by positivity
    have : 0 ≤ ((N : ℝ) + n * A) * (N : ℝ) ^ (a : ℝ) := by positivity
    have : 0 ≤ ((N : ℝ) + n * R) * (N : ℝ) ^ (b : ℝ) := by positivity
    linarith
  have h3 : ((N : ℝ) + n * A) * (N : ℝ) ^ (a : ℝ) +
      ((N : ℝ) + n * R) * (N : ℝ) ^ (b : ℝ) ≤ C := by
    unfold C tileCost
    have := Nat.cast_nonneg (α := ℝ) n
    have : 0 ≤ n * ((A : ℝ) + R + 1) := by positivity
    have : 0 ≤ (N : ℝ) ^ (cP : ℝ) + ((N : ℝ) + 1) ^ 2 := by positivity
    linarith
  have h4 : 1 ≤ C := (Real.one_le_rpow hN' (Nat.cast_nonneg _)).trans h1
  push_cast
  change _ ≤ (48 * (KP : ℝ) + 48 * cU + 3 + kb) * C
  linarith [hpow a ha A, hpow b hb R, mul_le_mul_of_nonneg_left h1
    (by exact_mod_cast hp : (0 : ℝ) ≤ KP),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) kb),
    mul_le_mul_of_nonneg_left h3 hu']

theorem read_cost (kb : ℕ) (D : RWLStruct) (n h m cP : ℕ) (KP cU a b : ℚ)
    (ω : Fin (2 * m) → D.Coin h) :
    ∀ (vs : List Vector) (s : Copies D (2 * m)),
    ((team maskProg kb D n h m cP KP cU a b ω).runFrom s vs).2 =
      ((team lenProg kb D n h m cP KP cU a b ω).runFrom s vs).2
  | [], _ => rfl
  | v :: vs, s => by
    let T := team lenProg kb D n h m cP KP cU a b ω
    exact congrArg ((T.step s v).2 + ·) (read_cost kb D n h m cP KP cU a b ω vs (T.step s v).1.2)

theorem tile_bound (kb : ℕ) (D : RWLStruct) (n h : ℕ)
    (hp : 0 ≤ KP) (hu : 0 ≤ cU) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : Tables n) (ω : Fin (2 * half n) → D.Coin h) (B : Block) (he : B.A = B.C)
    (hs : B.C * B.C ≤ B.B) (vs : List Vector) (hl : vs.length = n) :
    let T := bundle (masks u) (team maskProg kb D n h (half n) cP KP cU a b ω)
    let N := (lenProg.init B).length
    let A := lenProg.nA B.C.toNat B.B.toNat
    let R := lenProg.nR B.C.toNat B.B.toNat
    ((T.pre B).2 : ℝ) + ((T.runFrom (T.pre B).1 vs).2 : ℝ) ≤
      sims n * (48 * KP + 48 * cU + 3 + kb) * tileCost cP a b n N A R := by
  intro T N A R
  let U := team maskProg kb D n h (half n) cP KP cU a b ω
  let cost := budPreQ cP KP N + (budPreQ cP KP N + budRunQ cU a b n N A R) +
    kb * (N + 1) ^ 2 + kb * (n * (A + R + 1))
  have h1 : (T.pre B).2 + (T.runFrom (T.pre B).1 vs).2 ≤ sims n * cost := by
    change Fintype.card (Trial n) * (U.pre B).2 +
      ((bundle (masks u) U).runFrom (B, fun _ => (U.pre B).1) vs).2 ≤ _
    rw [bundle_cost, sims, mul_assoc]
    have heq (k : ℕ) : Fintype.card (Trial n) * k = ∑ _ : Trial n, k := by simp
    rw [heq, heq (2 * half n * cost), ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    refine (Nat.add_le_add_left (read_cost kb D n h (half n) cP KP cU a b ω
      (vs.map (masked (masks u t))) (U.pre B).1).le _).trans ?_
    exact randTile_cost lenProg_good kb D h (2 * half n) ω (budPreQ cP KP)
      (fun N A R => budPreQ cP KP N + budRunQ cU a b n N A R) B he hs
      (vs.map (masked (masks u t))) n (by rw [List.length_map, hl])
  rw [← Nat.cast_add, mul_assoc]
  refine (Nat.cast_le.mpr h1).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (one_budget kb n N A R
    (List.length_pos_iff.mpr (lenProg_good.ne _)) hp hu ha hb) (Nat.cast_nonneg _)

end Masks
end RangeLIS.Lower.Whole
