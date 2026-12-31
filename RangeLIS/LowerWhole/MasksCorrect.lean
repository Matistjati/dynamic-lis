module

public import RangeLIS.LowerWhole.MasksBundle

/-!
# All products are correct with probability at least two thirds

Use at most `n²` tiles. Inside a tile, union over at most `n²` isolation problems and
at most `n²` votes per mask. The factor of three in `half` pays for all trials and scales.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Voting

/-- The same random seed can be used throughout the tiling. -/
theorem square {Ω : Type} [Fintype Ω] [Nonempty Ω] (kb : ℕ) (z : ℕ → Sizes)
    (T : Ω → TileAlg) (n : ℕ) (M : ℕ → ℕ → Bool) (vs : List (ℕ → Bool)) (hn : 1 ≤ n)
    (q : ℝ) (hq : 0 ≤ q) (hsmall : (n : ℝ) ^ 2 * q ≤ 1 / 3)
    (ht : ∀ i j,
      let B := tileBlock n (z n) M i j
      let V := vs.map (fun v => tileVec n (z n) v j)
      pr (fun w => output (T w) B V ≠ V.map (fun v => B.answers v B.C.toNat)) ≤ q) :
    2 / 3 ≤ pr (fun w => ((tiled kb z (T w)).runFrom
      ((tiled kb z (T w)).pre n M).1 vs).1 = vs.map (mv n M)) := by
  let X := nBlk n (z n).c
  let Y := nBlk n ((z n).c * (z n).b)
  let bad := fun (t : ℕ × ℕ) (w : Ω) =>
    let B := tileBlock n (z n) M t.1 t.2
    let V := vs.map (fun v => tileVec n (z n) v t.2)
    output (T w) B V ≠ V.map (fun v => B.answers v B.C.toNat)
  have he := Counting.union_le (range X ×ˢ range Y) bad (fun t _ => ht t.1 t.2)
  rw [card_product, card_range, card_range] at he
  have hc : X * Y ≤ n ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (nBlk_le (z n).hc) (nBlk_le (Nat.mul_pos (z n).hc (z n).hb))
  have hU := he.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hq).trans hsmall)
  have hs := Counting.compl (fun w => ∃ t ∈ range X ×ˢ range Y, bad t w)
  refine le_trans (b := pr (fun w => ¬ ∃ t ∈ range X ×ˢ range Y, bad t w)) (by linarith)
    (Counting.mono ?_)
  intro w hw
  refine tiled_correct kb z (T w) n hn M vs ?_
  intro i hi j hj
  exact of_not_not fun h => hw ⟨(i, j), mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩, h⟩

end Voting

namespace Masks

open Voting

/-- A coarse bound used only in the error estimate. -/
theorem trial_count {n : ℕ} (hn : 1 ≤ n) : Fintype.card (Trial n) ≤ 6912 * n ^ 5 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hl := Nat.log_lt_self 2 (show 48 * n ^ 4 ≠ 0 by positivity)
  have ht := Nat.log_le_self 2 n
  calc copiesHalf n * (bits n + 1)
      ≤ (36 * (48 * n ^ 4)) * (4 * n) := by
        unfold copiesHalf bits; exact Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

/-- Probability bound for the OR in a tile. -/
noncomputable def err (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * (35 / 36) ^ copiesHalf n +
    Fintype.card (Trial n) * ((n : ℝ) ^ 2 * (35 / 36) ^ half n)

theorem err_le {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) ^ 2 * err n ≤ 1 / 3 := by
  let p := (35 / 36 : ℝ) ^ copiesHalf n
  have hp : 0 ≤ p := by positivity
  have h := copies_err n
  have h1 : (n : ℝ) ^ 4 * p ≤ 1 / 48 := by unfold p; linarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 3
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (Fintype.card (Trial n) : ℝ) ≤ 6912 * (n : ℝ) ^ 8 := by
    refine le_trans (b := 6912 * (n : ℝ) ^ 5) (by exact_mod_cast trial_count hn) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by decide)) (by norm_num)
  have he : (35 / 36 : ℝ) ^ half n = p ^ 3 := by
    rw [half, Nat.mul_comm, pow_mul]
  rw [err, he]
  change (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * p + _ * ((n : ℝ) ^ 2 * p ^ 3)) ≤ _
  calc
    _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * p + 6912 * (n : ℝ) ^ 8 * ((n : ℝ) ^ 2 * p ^ 3)) := by
      gcongr
    _ = (n : ℝ) ^ 4 * p + 6912 * ((n : ℝ) ^ 4 * p) ^ 3 := by ring
    _ ≤ 1 / 3 := by linarith

variable (kb : ℕ) (D : RWLStruct) {cP : ℕ} {KP cU a b : ℚ}

theorem correct {x y H : ℕ} (ht : TileExps x y H)
    (hd : D.RCorrectUpTo (· % 2))
    (hc : D.RCostW cP KP (fun N => (cU : ℝ) * (N : ℝ) ^ (a : ℝ))
      (fun N => (cU : ℝ) * (N : ℝ) ^ (b : ℝ))) (hu : 0 ≤ cU) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ROMvCorrect (rmasksAlg kb x y H D cP KP cU a b) := by
  intro n M vs hn hvs
  let z := sizes x y H n
  let h := horizonW lenProg z n
  let T := team maskProg kb D n h (half n) cP KP cU a b
  let U := fun w : Tables n × (Fin (2 * half n) → D.Coin h) =>
    bundle (masks w.1) (T w.2)
  refine square kb (sizes x y H) U n M vs hn (err n) (by unfold err; positivity) (err_le hn) ?_
  intro i j B V
  have hl : V.length = n := by rw [List.length_map, hvs]
  obtain ⟨hs, -, hcn⟩ := sizes_ok ht hn
  have hC : B.C.toNat = z.c := Int.toNat_natCast _
  have hA : B.A ≤ n := by change (z.c : ℤ) ≤ n; exact_mod_cast hcn
  have hsq : B.C * B.C ≤ B.B := by change (z.c : ℤ) * z.c ≤ z.b; exact_mod_cast hs
  have hN : (n : ℝ) * B.C.toNat ≤ (n : ℝ) ^ 2 := by
    rw [hC, sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcn) (Nat.cast_nonneg _)
  let ok := fun w => output (U w) B V = V.map (fun v => B.answers v B.C.toNat)
  have he : 1 - err n ≤ pr ok := by
    unfold err
    refine Counting.combine (Missed B V) ok (by positivity)
      ((missed_le B V hl).trans (mul_le_mul_of_nonneg_right hN (by positivity))) ?_
    intro u good
    let W := fun t => V.map (masked (masks u t))
    let bad := fun t ω => output (T ω) B (W t) ≠
      (W t).map (fun v => observed B v B.C.toNat)
    have bound : ∀ t ∈ univ, pr (bad t) ≤ (n : ℝ) ^ 2 * (35 / 36) ^ half n := by
      intro t _
      have hw : (W t).length = n := by rw [List.length_map, hl]
      obtain ⟨hN', ho, -⟩ := inside lenProg_good z n M i j (W t) hs hw
      exact (trial_error B (W t) kb D h hw hsq rfl hN' ho hd hc hu ha hb).trans
        (mul_le_mul_of_nonneg_right hN (by positivity))
    have hb' := Counting.union_le univ bad bound
    rw [card_univ] at hb'
    refine (Counting.mono ?_).trans hb'
    intro ω hw
    by_contra hn'
    apply hw
    exact bundle_out B hA u (T ω) V (fun _ => ((T ω).pre B).1)
      (fun v hv k hk hk' => good ⟨v, hv, k, hk, hk'⟩)
      (fun t => of_not_not fun hh => hn' ⟨t, mem_univ _, hh⟩)
  change pr (fun w => ¬ ok w) ≤ _
  rw [Counting.compl]; linarith

end Masks
end RangeLIS.Lower.Whole
