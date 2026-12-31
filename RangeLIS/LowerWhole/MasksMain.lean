module

public import RangeLIS.LowerWhole.MasksCost
public import RangeLIS.LowerWhole.MasksCorrect

/-!
# Paid parity tradeoff

The extra logarithmic factors for masks are absorbed into half of the power saving.
The program never tests a product or uses a later vector to choose its operations.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Masks

theorem fast_bound (kb : ℕ) (D : RWLStruct) {x y H cP : ℕ} {KP cU a b : ℚ} {δ : ℝ}
    (s : Shape x y H cP a b x δ) (hp : 0 ≤ KP) (hu : 0 ≤ cU) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rmasksAlg kb x y H D cP KP cU a b) := by
  obtain ⟨G, hG, ht⟩ := tiled_total s 2200 (by norm_num)
  let σ := δ / H / 2
  have hH : (0 : ℝ) < H := by exact_mod_cast s.H_ge.1
  have hσ : 0 < σ := div_pos (div_pos s.h0 hH) (by norm_num)
  let E : ℝ := 48 * KP + 48 * cU + 3 + kb
  let L : ℝ := (72 * (96 + 8 / (σ / 3))) ^ 3
  have hp' : (0 : ℝ) ≤ KP := by exact_mod_cast hp
  have hu' : (0 : ℝ) ≤ cU := by exact_mod_cast hu
  have he : 0 ≤ E := by unfold E; positivity
  refine ⟨σ, hσ, G * (L * E), ?_⟩
  intro n M vs ω hn hvs
  let T := bundle (masks ω.1)
    (Voting.team maskProg kb D n (horizonW lenProg (sizes x y H n) n) (half n) cP KP cU a b ω.2)
  have hk : (kb : ℝ) ≤ sims n * E :=
    (show (kb : ℝ) ≤ E by unfold E; linarith).trans
      (le_mul_of_one_le_left he (Nat.one_le_cast.mpr (sims_pos _)))
  refine (ht kb T n M vs (sims n * E) hn hvs hk ?_).trans ?_
  swap
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    calc
      _ ≤ G * (L * (n : ℝ) ^ σ * E) * (n : ℝ) ^ (3 - δ / H) := by
        have := sims_le hσ hn
        gcongr
      _ = G * (L * E) * ((n : ℝ) ^ σ * (n : ℝ) ^ (3 - δ / H)) := by ring
      _ = G * (L * E) * (n : ℝ) ^ (3 - σ) := by
        rw [← Real.rpow_add hn0, show σ + (3 - δ / H) = 3 - σ by unfold σ; ring]
  · intro i j
    let B := tileBlock n (sizes x y H n) M i j
    have hc : B.C.toNat = root H n ^ x := Int.toNat_natCast _
    have hb' : B.B.toNat = root H n ^ y := Int.toNat_natCast _
    have hs : B.C * B.C ≤ B.B := by
      change ((sizes x y H n).c : ℤ) * (sizes x y H n).c ≤ (sizes x y H n).b
      exact_mod_cast (Voting.sizes_ok s.exps hn).1
    have sz := lenProg_good.size B rfl hs
    have hw := lenProg_within x y
    have hr := root_pos H n
    have bound := tile_bound (cP := cP) kb D (h := horizonW lenProg (sizes x y H n) n)
      n hp hu ha hb ω.1 ω.2 B rfl hs (vs.map (fun v => tileVec n (sizes x y H n) v j))
      (by rw [List.length_map, hvs])
    dsimp only at bound
    rw [hc, hb'] at sz bound
    exact ⟨(lenProg.init B).length, lenProg.nA (root H n ^ x) (root H n ^ y),
      lenProg.nR (root H n ^ x) (root H n ^ y),
      Nat.one_le_cast.mpr (List.length_pos_iff.mpr (lenProg_good.ne _)),
      (Nat.cast_le.mpr sz).trans (hw.sz _ hr), Nat.cast_nonneg _, hw.nA _ hr,
      Nat.cast_nonneg _, hw.nR _ hr, bound⟩

end Masks

theorem masks_reduction (kb : ℕ) (D : RWLStruct)
    (hD : D.RCorrectUpTo (· % 2)) (cP KP a b : ℝ) (U Q : ℕ → ℝ)
    (hcost : D.RCostW cP KP U Q) (hU : Rate U a) (hQ : Rate Q b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h5 : a < 1 / 5) (hab : 2 * a + b < 1) :
    ∃ (x y H cP' : ℕ) (KP' cU' a' b' : ℚ),
      TileExps x y H ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧ 0 ≤ b' ∧
      ROMvCorrect (rmasksAlg kb x y H D cP' KP' cU' a' b') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rmasksAlg kb x y H D cP' KP' cU' a' b') := by
  obtain ⟨a', b', haa, hbb, h5', hab'⟩ := round5 h5 hab
  obtain ⟨KP', cU', qK, qc, hcost'⟩ := rround hcost hU hQ haa hbb
  have ha' : (0 : ℝ) ≤ a' := ha.trans haa.le
  have hb' : (0 : ℝ) ≤ b' := hb.trans hbb.le
  have qa : 0 ≤ a' := by exact_mod_cast ha'
  have qb : 0 ≤ b' := by exact_mod_cast hb'
  obtain ⟨x, y, H, δ, s⟩ := exists_shape (cP := ((⌈cP⌉₊ : ℕ) : ℝ)) ha' hb' h5' hab'
  exact ⟨x, y, H, ⌈cP⌉₊, KP', cU', a', b', s.exps, qK, qc, qa, qb,
    Masks.correct kb D s.exps hD hcost' qc qa qb, Masks.fast_bound kb D s qK qc qa qb⟩

end RangeLIS.Lower.Whole
