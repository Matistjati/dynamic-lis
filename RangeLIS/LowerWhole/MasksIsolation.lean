module

public import RangeLIS.LowerWhole.MasksProb

/-!
# Isolating one of a fixed set of lists

For `s > 0` hit lists choose retention probability `p` with `1/4 ≤ s p ≤ 1/2`.
The chance of isolating one is at least `s p (1 - (s-1)p) ≥ 1/8`.
The same cutoff need not work for different sets of hits.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Masks

open Counting

variable {n : ℕ}

def isolates (S : Finset (Fin n)) (m : ℤ → Bool) : Prop :=
  ∃ i ∈ S, ∀ j ∈ S, (m ((j.val : ℤ) + 1) = true ↔ j = i)

theorem keep_at (u : Ranks n) (h : ℕ) (j : Fin n) :
    keep u h ((j.val : ℤ) + 1) = true ↔ (u j).val < 2 ^ h := by
  simp [keep, j.isLt]

theorem rank_pr (h : ℕ) (hh : h < bits n) :
    pr (fun x : Fin (2 ^ bits n) => x.val < 2 ^ h) = (2 : ℝ) ^ h / 2 ^ bits n := by
  let k : Fin (2 ^ bits n) := ⟨2 ^ h, Nat.pow_lt_pow_right (by decide) hh⟩
  have he : univ.filter (fun x : Fin (2 ^ bits n) => x.val < 2 ^ h) = Iio k := by
    ext x; simp [Fin.lt_def, k]
  rw [pr_eq, he, Fin.card_Iio, Fintype.card_fin]
  simp [k]

theorem single_pr (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (h : ℕ) (hh : h < bits n) :
    let p := (2 : ℝ) ^ h / 2 ^ bits n
    pr (fun u : Ranks n => ∀ j ∈ S, keep u h ((j.val : ℤ) + 1) = true ↔ j = i) =
      p * (1 - p) ^ (S.card - 1) := by
  intro p
  let f := fun (j : Fin n) (x : Fin (2 ^ bits n)) => j ∈ S → (x.val < 2 ^ h ↔ j = i)
  have he : (fun u : Ranks n => ∀ j ∈ S, keep u h ((j.val : ℤ) + 1) = true ↔ j = i) =
      fun u => ∀ j, f j (u j) := by simp only [f, keep_at]
  rw [he, indep]
  have hsub : S ⊆ univ := subset_univ _
  rw [← prod_subset hsub]
  · rw [← mul_prod_erase _ _ hi]
    have hi' : pr (f i) = p := by simpa [f, hi] using rank_pr (n := n) h hh
    rw [hi', ← card_erase_of_mem hi, ← prod_const]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    have hc := Counting.compl (fun x : Fin (2 ^ bits n) => x.val < 2 ^ h)
    rw [rank_pr h hh] at hc
    simpa [f, hj, hne] using hc
  · intro j _ hj
    exact all_true fun _ ha => absurd ha hj

theorem isolate_pr (S : Finset (Fin n)) (h : ℕ) (hh : h < bits n) :
    let p := (2 : ℝ) ^ h / 2 ^ bits n
    pr (fun u : Ranks n => isolates S (keep u h)) =
      S.card * p * (1 - p) ^ (S.card - 1) := by
  intro p
  unfold isolates
  rw [disjoint_union S (fun i (u : Ranks n) =>
    ∀ j ∈ S, keep u h ((j.val : ℤ) + 1) = true ↔ j = i)]
  · rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl (fun i hi => single_pr S i hi h hh)
  · intro i hi j _ u h1 h2
    exact (h2 i hi).mp ((h1 i hi).mpr rfl)

theorem scale (s : ℕ) (hs : 0 < s) (hsn : s ≤ n) :
    ∃ h < bits n, 1 / 4 ≤ (s : ℝ) * (2 ^ h / 2 ^ bits n) ∧
      (s : ℝ) * (2 ^ h / 2 ^ bits n) ≤ 1 / 2 := by
  let l := Nat.log 2 s
  have hl : l ≤ Nat.log 2 n := Nat.log_mono_right hsn
  let h := Nat.log 2 n - l
  have he : bits n = l + 2 + h := by unfold bits h; omega
  have hx : (2 : ℝ) ^ h / 2 ^ bits n = 1 / (4 * 2 ^ l) := by
    rw [he, pow_add, pow_add]
    field_simp
    ring
  have h1 : (2 : ℝ) ^ l ≤ s := by exact_mod_cast Nat.pow_log_le_self 2 hs.ne'
  have h2 : (s : ℝ) < 2 ^ (l + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
  rw [pow_succ] at h2
  refine ⟨h, by omega, ?_⟩
  rw [hx, ← mul_div_assoc, mul_one]
  constructor <;> field_simp <;> linarith

/-- One of the tried cutoffs isolates a hit list with probability at least one eighth. -/
theorem isolate_one (S : Finset (Fin n)) (hs : S.Nonempty) :
    ∃ h : Fin (bits n + 1), 1 / 8 ≤ pr (fun u : Ranks n => isolates S (keep u h.val)) := by
  have hs' := card_pos.mpr hs
  obtain ⟨h, hh, hlo, hhi⟩ := scale S.card hs' (by simpa using card_le_univ S)
  refine ⟨⟨h, by omega⟩, ?_⟩
  change _ ≤ pr (fun u : Ranks n => isolates S (keep u h))
  rw [isolate_pr S h hh]
  let p := (2 : ℝ) ^ h / 2 ^ bits n
  have hp : 0 ≤ p := by positivity
  have hq : p ≤ 1 / 2 := (le_mul_of_one_le_left hp (Nat.one_le_cast.mpr hs')).trans hhi
  have ha : ((S.card - 1 : ℕ) : ℝ) * p ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (by gcongr; omega : ((S.card - 1 : ℕ) : ℝ) ≤ S.card) hp).trans hhi
  have hb : (1 / 2 : ℝ) ≤ (1 - p) ^ (S.card - 1) := by
    rw [sub_eq_add_neg]
    exact le_trans (by linarith) (one_add_mul_le_pow (a := -p) (by linarith) _)
  have hprod := mul_le_mul hlo hb (by norm_num) (by positivity)
  change _ ≤ S.card * p * (1 - p) ^ (S.card - 1)
  change (1 / 4 : ℝ) * (1 / 2) ≤ S.card * p * (1 - p) ^ (S.card - 1) at hprod
  linarith

/-- Use a common base for the two exponential tails in the final union bound. -/
theorem miss_one (S : Finset (Fin n)) (hs : S.Nonempty) :
    ∃ h : Fin (bits n + 1), pr (fun u : Ranks n => ¬ isolates S (keep u h.val)) ≤ 35 / 36 := by
  obtain ⟨h, hh⟩ := isolate_one S hs
  refine ⟨h, ?_⟩
  rw [Counting.compl]
  linarith

def Miss (S : Finset (Fin n)) (u : Tables n) : Prop :=
  S.Nonempty ∧ ∀ t, ¬ isolates S (masks u t)

/-- All scales and trials for one fixed set of hit lists. -/
theorem miss_pr (S : Finset (Fin n)) : pr (Miss S) ≤ (35 / 36) ^ copiesHalf n := by
  by_cases hs : S.Nonempty
  · obtain ⟨h, hh⟩ := miss_one S hs
    let bad := fun u : Ranks n => ¬ isolates S (keep u h.val)
    refine (Counting.mono (q := fun u : Tables n => ∀ i, bad (u i))
      (fun u hu i => hu.2 (i, h))).trans ?_
    rw [indep (fun _ => bad), prod_const, card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (nn _) hh _
  · have he : Miss S = fun _ => False := by funext u; simp [Miss, hs]
    rw [he, pr_eq]
    simp only [filter_false, card_empty, Nat.cast_zero, zero_div]
    positivity

end Masks
end RangeLIS.Lower.Whole
