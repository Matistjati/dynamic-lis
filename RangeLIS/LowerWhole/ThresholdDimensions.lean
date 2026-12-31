module

public import RangeLIS.LowerWhole.ThresholdDimensionsRuns

/-!
# Exact dimensions of the three arrays

`Data.array_exact` works for both choices of sign in the start runs. Counting all
candidate positions, including padding, gives the lower-order terms. At the threshold
exponents `Block.family_sizes` gives the polynomial, including the leading term
`48 d⁵` for the marker array, and the number of added positions.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Data

open Dimensions Site

variable (d : Data)

theorem gates_exact (a : ℤ) (ha : 1 ≤ a ∧ a ≤ d.A) :
    ((d.gates a).length : ℤ) = d.w + a * (d.C - 1) := by
  let m := d.w + a * (d.C - 1)
  let f := fun t : ℤ => 2 * t + a
  have hc := d.cpos
  have hw := d.ea.trans d.eb
  have hm : 0 ≤ m := add_nonneg (by omega) (mul_nonneg (by omega) (by omega))
  have hu : 2 * d.w + a * (2 * d.C - 1) ≤ d.Z := by
    have := Int.mul_le_mul_of_nonneg_right ha.2 (by omega : 0 ≤ 2 * d.C - 1)
    unfold Z
    linarith [d.Ap]
  have hi : Function.Injective f := by intro i j h; unfold f at h; omega
  have he (z : ℤ) : z ∈ d.gateBins a ↔ z ∈ (ints 1 m).map f := by
    have e : 2 * d.w + a * (2 * d.C - 1) = 2 * m + a := by unfold m; ring
    rw [gateBins, List.mem_filter, List.mem_reverse, mem_ints, decide_eq_true_eq, List.mem_map]
    simp only [mem_ints, proper, f]
    constructor
    · rintro ⟨_, hp, hlo, hhi⟩
      exact ⟨(z - a) / 2, by omega⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨by omega, by omega, by omega, by omega⟩
  have hn : (d.gateBins a).Nodup := (List.nodup_reverse.mpr (ord_ints _ _).nodup).filter _
  have hn' := (ord_ints 1 m).nodup.map hi
  have h : (d.gateBins a).length = ((ints 1 m).map f).length :=
    Nat.le_antisymm (hn.length_le_of_subset fun z hz => (he z).mp hz)
      (hn'.length_le_of_subset fun z hz => (he z).mpr hz)
  rw [gates, List.length_map]
  change ((d.gateBins a).length : ℤ) = m
  rw [h, List.length_map, len_pos hm]

theorem rest_exact :
    2 * (d.rest.length : ℤ) = (d.C - 1) * d.A * (d.A + 1) +
      2 * (d.w + d.Z * (8 * d.C ^ 2 + 24 * d.C)) * d.A := by
  refine affine d.stage d.A _ _ (by have := d.Ap; omega) (fun a ha => ?_)
  rw [stage, List.length_append, Nat.cast_add, d.gates_exact a (mem_ints.mp ha), d.body_exact a]
  ring

theorem ends_exact (f : ℤ → ℤ → Site) : ((d.ends f).length : ℤ) = d.Z * (8 * d.C + 4) :=
  le_antisymm (d.len_ends f) (d.ends_eq f)

theorem array_exact : 2 * (d.array.length : ℤ) = d.twiceSize := by
  simp only [array, raw, tail, core, List.length_map, List.length_append, List.length_cons,
    List.length_nil, Nat.cast_add, Nat.cast_zero, Nat.cast_one, ends_exact, body_exact, twiceSize]
  linarith [d.rest_exact]

end Data

namespace Block

variable (b : Block)

theorem marker_size : 2 * ((parProg.init b).length : ℤ) = b.base.twiceSize := by
  change 2 * ((b.at' zeros b.C b.w).length : ℤ) = _
  rw [b.at_eq zeros b.last b.lastLine]
  exact (b.data zeros b.last b.lastLine).array_exact

theorem mask_size : ((maskProg.init b).length : ℤ) + 1 = (parProg.init b).length := by
  have h := (b.paid zeros b.last b.first_group).paid_length
  have hm : 2 * (((b.paid zeros b.last b.first_group).array).length : ℤ) = b.base.twiceSize :=
    (b.paid zeros b.last b.first_group).array_exact
  change ((maskProg.init b).length : ℤ) + 1 = _ at h
  linarith [b.marker_size]

theorem extra_size :
    ((thresholdProg.init b).length : ℤ) = (parProg.init b).length + 2 * (b.level : ℤ) - 1 := by
  rw [b.initK_len]
  change ((b.totalN : ℕ) : ℤ) = (b.at' zeros b.C b.w).length + 2 * (b.level : ℤ) - 1
  unfold totalN level
  omega

theorem family_sizes (e : b.A = b.C) (h : b.B = b.C * b.C) : b.FamilySizes := by
  have hn : 2 * ((parProg.init b).length : ℤ) = twiceN b.C := by
    rw [b.marker_size]
    simp only [Data.twiceSize, Data.Z, base, data, w, e, h, twiceN]
    ring
  have hk : (b.level : ℤ) = keySize b.C := by
    rw [level, Nat.cast_add, Nat.cast_one, b.height_eq]
    unfold target w keySize
    rw [e, h]
    ring
  refine ⟨hn, b.mask_size, hk, b.extra_size, ?_, ?_⟩
  · have hc := b.cp
    unfold twiceN at hn
    linarith [show 0 < b.C ^ 2 by positivity, show 0 < b.C ^ 3 by positivity,
      show 0 < b.C ^ 4 by positivity]
  · have hc := b.cp
    unfold twiceN at hn
    have hl (m : ℕ) (h : m ≤ 4) : b.C ^ m ≤ b.C ^ 4 := pow_le_pow_right₀ hc h
    linarith [hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), hl 3 (by decide)]

end Block
end RangeLIS.Lower.Whole
