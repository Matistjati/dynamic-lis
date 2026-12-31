module

public import RangeLIS.LowerWhole.ThresholdDefs

/-!
# The threshold array at a marker read

The high prefix and the rest compete by maximum. Below the new sentinel,
all active tail entries can extend every chain in the old array.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Threshold

theorem monotone {xs ys : List ℤ} (h : xs.Sublist ys) : lis xs ≤ lis ys := by
  obtain ⟨s, hs, inc, sz⟩ := exists_lis xs
  have := le_lis (hs.trans h) inc
  omega

theorem high_first {xs ys : List ℤ} (inc : xs.Pairwise (· < ·))
    (h : ∀ x ∈ xs, ∀ y ∈ ys, y ≤ x) :
    lis (xs ++ ys) = max xs.length (lis ys) := by
  apply le_antisymm
  · obtain ⟨s, hs, hinc, sz⟩ := exists_lis (xs ++ ys)
    obtain ⟨a, b, rfl, ha, hb⟩ := List.sublist_append_iff.mp hs
    obtain ⟨_, rb, ab⟩ := List.pairwise_append.mp hinc
    have := ha.length_le
    have := le_lis hb rb
    cases a with
    | nil => simp only [List.nil_append] at sz; omega
    | cons x a =>
      cases b with
      | nil => rw [List.append_nil] at sz; omega
      | cons y b =>
        exact (not_lt.mpr (h x (ha.subset List.mem_cons_self) y
          (hb.subset List.mem_cons_self)) (ab x List.mem_cons_self y List.mem_cons_self)).elim
  · exact max_le (le_lis (List.sublist_append_left _ _) inc)
      (monotone (List.sublist_append_right _ _))

theorem low_first {xs ys : List ℤ} (inc : ys.Pairwise (· < ·))
    (h : ∀ x ∈ xs, ∀ y ∈ ys, x < y) : lis (xs ++ ys) = lis xs + ys.length := by
  apply le_antisymm
  · obtain ⟨s, hs, hinc, sz⟩ := exists_lis (xs ++ ys)
    obtain ⟨a, b, rfl, ha, hb⟩ := List.sublist_append_iff.mp hs
    have := le_lis ha (List.pairwise_append.mp hinc).1
    have := hb.length_le
    rw [List.length_append] at sz
    omega
  · obtain ⟨s, hs, hinc, sz⟩ := exists_lis xs
    have := le_lis (hs.append (List.Sublist.refl ys))
      (List.pairwise_append.mpr ⟨hinc, inc, fun x hx => h x (hs.subset hx)⟩)
    rw [List.length_append] at this
    omega

end Threshold

namespace Block

variable (b : Block) (v : Vector) {j k ℓ : ℤ}

theorem target_pos (hj : b.row j) : 1 ≤ b.target j := by
  have := b.query_empty zeros hj (by rintro ⟨a, r, _, _, h⟩; cases h)
  omega

theorem target_mono (hj : b.row j) (h : j ≤ k) : b.target j ≤ b.target k := by
  have hh : b.target k - b.target j =
      (k - j) * (16 * b.w + 8 * (b.A + 1) * (j + k - 1) + 6 * b.A + 16) := by
    unfold target; ring
  have := b.ap
  have := b.w_ge
  have := hj.1
  have : 0 ≤ (b.A + 1) * (j + k - 1) :=
    mul_nonneg (by omega) (by omega)
  apply sub_nonneg.mp
  rw [hh]
  exact mul_nonneg (by omega) (by linarith)

theorem height_eq : (b.height : ℤ) = b.target b.C :=
  Int.toNat_of_nonneg (by have := b.target_pos b.last; omega)

theorem height_pos : 1 ≤ b.height := by have := b.height_eq; have := b.target_pos b.last; omega

theorem base_bounds : 1 ≤ b.base.cap ∧ b.base.cap ≤ 2 * ((b.at' zeros b.C b.w).length : ℤ) := by
  let d := b.data zeros b.last b.lastLine
  have hp := d.array_range (y := d.cap) (by simp [Data.array])
  have hc := d.cap_le b.w_ge
  have he := d.paid_length
  rw [b.at_eq _ b.last b.lastLine]
  change 1 ≤ d.cap ∧ d.cap ≤ 2 * (d.array.length : ℤ)
  omega

theorem ceiling_small : SmallVal b.totalN b.ceilingVal := by
  have := b.base_bounds
  unfold SmallVal totalN ceilingVal
  omega

theorem guard_len : b.guardRun.length = b.height := by simp [guardRun]

theorem guard_inc : b.guardRun.Pairwise (· < ·) := by
  rw [guardRun, List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h => by omega

theorem guard_range {x : ℤ} (hx : x ∈ b.guardRun) :
    b.ceilingVal < x ∧ x ≤ 2 * (b.totalN : ℤ) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have := List.mem_range.mp hi
  have := b.base_bounds
  unfold totalN ceilingVal
  omega

theorem at_range (hj : b.row j) (hl : b.group ℓ) {x : ℤ} (hx : x ∈ b.at' v j ℓ) :
    1 ≤ x ∧ x ≤ b.base.cap := by
  rw [b.at_eq _ hj hl] at hx
  exact (b.data v hj hl).array_range hx

theorem middle_range (hj : b.row j) (hl : b.group ℓ) {x : ℤ} (hx : x ∈ b.middle v j ℓ) :
    1 ≤ x ∧ x ≤ b.ceilingVal := by
  rcases List.mem_append.mp hx with hx | hx
  · have := b.at_range v hj hl hx
    unfold ceilingVal; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have := b.base_bounds
    have := List.mem_range.mp hi
    unfold ceilingVal
    split <;> omega

theorem protected_len (hj : b.row j) (hl : b.group ℓ) :
    (b.protectedArr v j ℓ).length = b.totalN := by
  simp only [protectedArr, List.length_append, b.guard_len, middle, b.at_length v hj hl,
    tailRun, List.length_map, List.length_range, List.length_cons, List.length_nil, totalN]
  omega

theorem protected_key (hj : b.row j) (hl : b.group ℓ) :
    RThreshold.key (b.protectedArr v j ℓ) = b.level := by
  rw [RThreshold.key, b.protected_len v hj hl]
  have h : (b.protectedArr v j ℓ).headD 1 = 2 * (b.totalN : ℤ) - b.height + 1 := by
    unfold protectedArr guardRun
    obtain ⟨m, hm⟩ : ∃ m, b.height = m + 1 := ⟨b.height - 1, by have := b.height_pos; omega⟩
    rw [hm, List.range_succ_eq_map]
    simp
  rw [h]; unfold level; omega

theorem protected_small (hj : b.row j) (hl : b.group ℓ) :
    SmallArr (b.protectedArr v j ℓ) := by
  intro x hx
  rw [b.protected_len v hj hl]
  have h : 1 ≤ b.ceilingVal ∧ b.ceilingVal ≤ 2 * (b.totalN : ℤ) := b.ceiling_small
  rcases List.mem_append.mp hx with hx | hx
  · have := b.guard_range hx
    exact ⟨by omega, this.2⟩
  rcases List.mem_append.mp hx with hx | hx
  · have := b.middle_range v hj hl hx
    exact ⟨this.1, by omega⟩
  · rw [List.mem_singleton.mp hx]; exact h

def active (j : ℤ) := b.height - (b.target j).toNat

theorem active_eq (hj : b.row j) : (b.active j : ℤ) = b.target b.C - b.target j := by
  have := b.height_eq
  have := b.target_mono hj hj.2
  have := b.target_pos hj
  unfold active; omega

theorem tail_kept (j : ℤ) :
    (b.tailRun j).filter (fun x => decide (x < b.ceilingVal)) =
      (List.range (b.active j)).map (fun i : ℕ => b.base.cap + i + 1) := by
  have h : b.active j ≤ b.height := Nat.sub_le _ _
  have split : List.range b.height = List.range (b.active j) ++
      (List.range (b.height - b.active j)).map (b.active j + ·) := by
    rw [← List.range_add, Nat.add_sub_of_le h]
  let f := fun i : ℕ => if i < b.active j then b.base.cap + i + 1 else b.ceilingVal
  change ((List.range b.height).map f).filter _ = _
  rw [split, List.map_append, List.filter_append, List.filter_eq_self.mpr,
    List.filter_eq_nil_iff.mpr,
    List.append_nil]
  · refine List.map_congr_left fun i hi => ite_eq_left (List.mem_range.mp hi)
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    simp [f]
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi
    rw [show f i = _ from ite_eq_left this, decide_eq_true_eq]
    unfold ceilingVal; omega

theorem guard_score (xs : List ℤ) (h : ∀ x ∈ xs, x ≤ b.ceilingVal) :
    lis (b.guardRun ++ (xs ++ [b.ceilingVal])) =
      max b.height (lis (xs.filter fun x => decide (x < b.ceilingVal)) + 1) := by
  rw [Threshold.high_first b.guard_inc, b.guard_len, capped h]
  intro x hx y hy
  have := b.guard_range hx
  rcases List.mem_append.mp hy with hy | hy
  · exact (h y hy).trans this.1.le
  · rw [List.mem_singleton.mp hy]; exact this.1.le

theorem protected_score (hj : b.row j) (hl : b.group ℓ) :
    let l := lis (b.protectedArr v j ℓ)
    (b.hit v j ℓ ∧ l = b.height) ∨ (¬ b.hit v j ℓ ∧ l = b.level) := by
  have hr : ∀ x ∈ b.middle v j ℓ, x ≤ b.ceilingVal :=
    fun _ hx => (b.middle_range v hj hl hx).2
  have ha : ∀ x ∈ b.at' v j ℓ, x ≤ b.base.cap := fun _ hx => (b.at_range v hj hl hx).2
  have h0 : ∀ x ∈ b.at' v j ℓ, decide (x < b.ceilingVal) = true := by
    intro x hx; have := ha x hx; rw [decide_eq_true_eq]; unfold ceilingVal; omega
  dsimp only [protectedArr]
  rw [b.guard_score _ hr, middle, List.filter_append, List.filter_eq_self.mpr h0, b.tail_kept]
  rw [Threshold.low_first, List.length_map, List.length_range, b.at_eq v hj hl]
  · have := b.active_eq hj
    have := b.height_eq
    unfold level
    rcases b.score v hj hl with h | h
    · exact .inl ⟨h.1, by omega⟩
    · exact .inr ⟨h.1, by omega⟩
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => by omega
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    have := ha x hx
    omega

end Block
end RangeLIS.Lower.Whole
