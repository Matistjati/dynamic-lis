module

public import RangeLIS.LowerWhole.ThresholdMain

/-!
# Promises for every allowed parameter tuple

Any prefix, including a request in which the copy is interrupted, is legal. The threshold
statement also covers the extra assignment and pins down the scale of the actual key.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

theorem TwoLengths.prefix {K : ℕ} {a : List ℤ} {ws p : Writes} (h : TwoLengths K a ws)
    (hp : p.IsPrefix ws) : TwoLengths K a p := by
  obtain ⟨t, rfl⟩ := hp
  refine ⟨h.1, h.2.1, fun l hl => h.2.2 _ ?_⟩
  have sub : ∀ (ps : Writes) (a : List ℤ), (lengthsA a ps).IsPrefix (lengthsA a (ps ++ t)) := by
    intro ps
    induction ps with
    | nil => exact fun _ => List.nil_prefix
    | cons w ps ih =>
      obtain ⟨i, y⟩ := w
      intro c
      exact (List.prefix_cons_inj _).mpr (ih (c.set i y))
  exact ((List.prefix_cons_inj (lis a)).mpr (sub p a)).subset hl

/-- All assignments in any fixed mask simulation are within the horizon and alphabet. -/
theorem mask_runs_inside {x y H n : ℕ} (ht : TileExps x y H) (hn : 1 ≤ n)
    (M : ℕ → ℕ → Bool) (vs : List (ℕ → Bool)) (hvs : vs.length = n)
    (i j : ℕ) (u : Masks.Tables n) (t : Masks.Trial n) :
    let z := sizes x y H n
    let B := tileBlock n z M i j
    let V := (vs.map (fun v => tileVec n z v j)).map (Masks.masked (Masks.masks u t))
    let a := maskProg.init B
    let O := maskProg.all B V
    let h := horizonW lenProg z n
    a ≠ [] ∧ SmallArr a ∧ a.length ≤ h ∧
      ∀ p : List WOp, p.IsPrefix O → WholeOps a.length p ∧ p.length ≤ h := by
  intro z B V a O h
  have hv : V.length = n := by rw [List.length_map, List.length_map, hvs]
  obtain ⟨hl, ho, -⟩ := Voting.inside lenProg_good z n M i j V (Voting.sizes_ok ht hn).1 hv
  have hs : WholeOps a.length O := all_small lenProg_good B V
  exact ⟨lenProg_good.ne B, lenProg_good.small B, hl, fun _ hp =>
    ⟨fun p v he => hs p v (hp.subset he), hp.length_le.trans ho⟩⟩

/-- The actual threshold and every prefix satisfy both the array promise and the size bound. -/
theorem threshold_runs_inside {x y H n : ℕ} (ht : TileExps x y H) (hy : y = 2 * x) (hn : 1 ≤ n)
    (M : ℕ → ℕ → Bool) (vs : List (ℕ → Bool)) (hvs : vs.length = n) (i j : ℕ) :
    let z := sizes x y H n
    let B := tileBlock n z M i j
    let V := vs.map (fun v => tileVec n z v j)
    let a := thresholdProg.init B
    let ws := asg₀ a (thresholdProg.all B V)
    let h := horizonW thresholdProg z n + 1
    let K := RThreshold.key a
    SmallArr a ∧ a.length ≤ h ∧ (a.length : ℝ) ^ (3 / 5 : ℝ) ≤
      (1231 : ℝ) ^ (3 / 5 : ℝ) * K ∧ (K : ℝ) ≤ 174 * (a.length : ℝ) ^ (3 / 5 : ℝ) ∧
      ∀ p : Writes, p.IsPrefix ws → TwoLengths K a p ∧ SmallWrites a.length p ∧ p.length ≤ h := by
  intro z B V a ws h K
  have hv : V.length = n := by rw [List.length_map, hvs]
  obtain ⟨hl, ho, -⟩ := Voting.inside thresholdProg_good z n M i j V (Voting.sizes_ok ht hn).1 hv
  have hz : B.B = B.C * B.C := by
    change ((root H n ^ y : ℕ) : ℤ) = ↑(root H n ^ x) * ↑(root H n ^ x : ℕ)
    rw [hy, two_mul, pow_add, Nat.cast_mul]
  have hk : K = B.level := B.protected_key Block.zeros B.last B.lastLine
  have ht' : a.length = B.totalN := B.initK_len
  have he := B.threshold_scale rfl hz
  rw [← hk, ← ht'] at he
  have hp : TwoLengths K a ws := RThreshold.promised B V
  have hs : SmallWrites a.length ws := small_asg (thresholdProg_good.ne B)
    (thresholdProg_good.small B) (all_small thresholdProg_good B V)
  have hw : ws.length ≤ h := by
    unfold ws asg₀ h
    rw [List.length_cons, asg_length]
    rw [length_eq_nums] at ho
    exact Nat.succ_le_succ ((Nat.le_add_right _ _).trans ho)
  exact ⟨thresholdProg_good.small B, Nat.le_succ_of_le hl, he.1, he.2, fun _ p =>
    ⟨hp.prefix p, fun i v hi => hs i v (p.subset hi), p.length_le.trans hw⟩⟩

end RangeLIS.Lower.Whole
