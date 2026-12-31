import RangeLIS.Machine.BlocksRoom
import RangeLIS.CubeBlock.SizeSnap

/-!
# The numbers of an operation fit (3): static scores, reading

`snap_read`: reading an oracle whose numbers, depth and number of vertices are at most `B` (`Nums.snap`), for **any** source and any place up to `2 ^ 50 Far σ`. `snap_read_near`: the answer is at most `(B + 1) ^ 2`, for all
arguments. A score is a sum along a path of the tree, so the depth is used.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS RangeLIS.Steps
open C.DynLIS.CubeBlock

variable {σ : Setting} {A B C : ℤ}

/-! ### Searches -/

theorem climb_safe (hC : 2 * C + 1 ≤ Top σ) {lo hi : ℤ} (h1 : |lo| ≤ C) (h2 : |hi| ≤ C) (x : ℤ) : K4.climb.Safe σ lo hi x := by
  refine ⟨fun lo hi _ => |lo| ≤ C ∧ |hi| ≤ C, ⟨h1, h2⟩, ?_⟩
  rintro lo hi x ⟨h1, h2⟩
  rw [abs_le] at h1 h2
  refine ⟨fun _ => ?_, fun _ _ => ?_, fun _ _ _ => ⟨abs_le.2 h1, ?_⟩, fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ⟨?_, abs_le.2 h2⟩, fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_⟩
  all_goals first | fits | (rw [abs_le]; constructor <;> omega)

theorem find_safe {S : Array DynLIS.CubeBlock.K4.Spot} (h : 2 * (S.size : ℤ) + 3 ≤ Top σ) (x y : ℤ) : K4.find.Safe σ S x y := by
  have : (0 : ℤ) ≤ S.size := Nat.cast_nonneg _
  exact ⟨by fits, first_safe (B := S.size + 1) (by omega) (by rw [abs_zero]; omega) (abs_le.2 (by constructor <;> omega)) fun _ _ _ => trivial⟩

/-! ### A score -/

theorem score_at (hB : 0 ≤ B) {cells : Array DynLIS.CubeBlock.K4.Cell} (h : ∀ c ∈ cells, Nums.score B c) (t : ℕ) :
    |(cells.getD t default).val| ≤ B ∧ |(cells.getD t default).lo.2| ≤ B ∧ |(cells.getD t default).hi.2| ≤ B := by
  have key : Nums.score B (cells.getD t default) := by
    rw [Array.getD_eq_getD_getElem?]
    by_cases ht : t < cells.size
    · rw [Array.getElem?_eq_getElem ht]; exact h _ (Array.getElem_mem ht)
    · rw [Array.getElem?_eq_none (not_lt.1 ht)]
      exact ⟨by simpa using hB, ⟨fun _ e => (by cases e), by simpa using hB⟩, fun _ e => (by cases e), by simpa using hB⟩
  exact ⟨key.1, key.2.1.2, key.2.2.2⟩

/-- A score is a sum of at most one number for each level. -/
theorem ask_near (hB : 0 ≤ B) (i : ℕ) : ∀ (H : DynLIS.CubeBlock.K4.Halves) (t : ℕ), Nums.halves B H → |(DynLIS.CubeBlock.K4.ask H i t).val| ≤ H.depth * B
  | .nil, t, _ => by simp [DynLIS.CubeBlock.K4.ask, DynLIS.CubeBlock.K4.Halves.depth]
  | .node m cells lo hi, t, ⟨_, h, h1, h2⟩ => by
    obtain ⟨a, b, c⟩ := score_at hB h t
    have m1 : (lo.depth : ℤ) * B ≤ (max lo.depth hi.depth : ℕ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left _ _) hB
    have m2 : (hi.depth : ℤ) * B ≤ (max lo.depth hi.depth : ℕ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right _ _) hB
    have m0 : (0 : ℤ) ≤ (max lo.depth hi.depth : ℕ) * B := mul_nonneg (Nat.cast_nonneg _) hB
    rw [DynLIS.CubeBlock.K4.Halves.depth, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    simp only [DynLIS.CubeBlock.K4.ask, val_bind, val_ite]
    split_ifs
    · rw [val_pure]; omega
    · split
      · rw [val_pure]; omega
      · have := ask_near hB i lo ‹ℕ› h1
        rw [val_bind, val_pure]; exact (abs_add_le _ _).trans (by omega)
    · split
      · rw [val_pure]; omega
      · have := ask_near hB i hi ‹ℕ› h2
        rw [val_bind, val_pure]; exact (abs_add_le _ _).trans (by omega)

theorem ask4_safe (hB : 0 ≤ B) {H : DynLIS.CubeBlock.K4.Halves} (h : Nums.halves B H) (hd : (H.depth : ℤ) * B ≤ Top σ) (i t : ℕ) : K4.ask.Safe σ H i t := by
  refine ⟨fun H _ _ => Nums.halves B H ∧ (H.depth : ℤ) * B ≤ Top σ, ⟨h, hd⟩, ?_⟩
  rintro H i t ⟨h, hd⟩
  have parts : ∀ {m cells lo hi}, H = .node m cells lo hi → (|(cells.getD t default).lo.2| ≤ B ∧ |(cells.getD t default).hi.2| ≤ B) ∧ (Nums.halves B lo ∧ (lo.depth : ℤ) * B + B ≤ Top σ) ∧ Nums.halves B hi ∧ (hi.depth : ℤ) * B + B ≤ Top σ := by
    rintro m cells lo hi rfl
    have m1 : (lo.depth : ℤ) * B ≤ (max lo.depth hi.depth : ℕ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left _ _) hB
    have m2 : (hi.depth : ℤ) * B ≤ (max lo.depth hi.depth : ℕ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right _ _) hB
    rw [DynLIS.CubeBlock.K4.Halves.depth, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hd
    exact ⟨(score_at hB h.2.1 t).2, ⟨h.2.2.1, by omega⟩, h.2.2.2, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro m cells lo hi e _ rfl _ _ u _
    obtain ⟨-, a, -⟩ := parts e; exact ⟨a.1, by omega⟩
  · rintro m cells lo hi e _ rfl _ _ u _ _ rfl
    obtain ⟨s, a, -⟩ := parts e
    have := ask_near hB i lo u a.1
    exact fit_abs ((abs_add_le _ _).trans (by have := s.1; omega))
  · rintro m cells lo hi e _ rfl _ _ u _
    obtain ⟨-, -, a⟩ := parts e; exact ⟨a.1, by omega⟩
  · rintro m cells lo hi e _ rfl _ _ u _ _ rfl
    obtain ⟨s, -, a⟩ := parts e
    have := ask_near hB i hi u a.1
    exact fit_abs ((abs_add_le _ _).trans (by have := s.2; omega))

/-! ### Reading -/

theorem depth_le {S : DynLIS.CubeBlock.K4.Snap} (hB : 0 ≤ B) (h : Nums.snap B S) : (S.tree.depth : ℤ) * B ≤ (B + 1) ^ 2 := by
  have := mul_le_mul_of_nonneg_right h.2.2.2.2.1 hB
  nlinarith

/-- **The answer**, for all arguments. -/
theorem snap_read_near {S : DynLIS.CubeBlock.K4.Snap} (hB : 0 ≤ B) (h : Nums.snap B S) (i : ℕ) (v : WaveLIS.Point) : |(DynLIS.CubeBlock.K4.read S i v).val| ≤ (B + 1) ^ 2 := by
  have top : 0 ≤ (B + 1) ^ 2 := by positivity
  have pr : ∀ p x y d, |(DynLIS.CubeBlock.K4.probe S i p x y d).val| ≤ (B + 1) ^ 2 := fun p x y d => by
    simp only [DynLIS.CubeBlock.K4.probe, val_bind, val_ite]
    split_ifs
    · exact (ask_near hB i _ _ h.2.2.2.1).trans (depth_le hB h)
    all_goals simpa using top
  simp only [DynLIS.CubeBlock.K4.read, val_bind]
  generalize (DynLIS.CubeBlock.K4.climb _ _ _).val = ds
  induction ds with
  | nil => simpa [DynLIS.CubeBlock.K4.best] using top
  | cons d ds ih =>
    simp only [DynLIS.CubeBlock.K4.best, val_bind, val_pure]
    have := abs_le.1 (pr (S.src.getD i (0, 0)) (2 * v.1) (2 * v.2) d)
    have := abs_le.1 ih
    rw [abs_le]; constructor <;> omega

/-- **Reading**, at any source. -/
theorem snap_read (R : Room σ B A) {S : DynLIS.CubeBlock.K4.Snap} (h : Nums.snap B S) (i : ℕ) {v : WaveLIS.Point} (h1 : |v.1| ≤ 2 ^ 50 * Far σ) (h2 : |v.2| ≤ 2 ^ 50 * Far σ) : Own.snapRead σ S i v := by
  have hB := R.one
  have l := R.lin
  have t := far_top σ
  rw [abs_le] at h1 h2
  refine fun _ _ => ⟨by fits, climb_safe (C := B + 1) (by omega) (by simp; omega) (h.1.trans (by omega)) _, by fits, by fits, ?_⟩
  rintro _ rfl
  have pr : ∀ p x y d, K4.probe.Safe σ S i p x y d := fun p x y d =>
    ⟨fun _ => find_safe (by have := h.2.2.2.2.2; omega) _ _, fun _ _ _ _ _ _ => ask4_safe (by omega) h.2.2.2.1 ((depth_le (by omega) h).trans (by omega)) _ _⟩
  exact ⟨fun S' i' _ _ _ _ => S' = S ∧ i' = i, ⟨rfl, rfl⟩, by rintro S i p x y a ⟨rfl, rfl⟩; exact ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => pr _ _ _ _⟩⟩

end RangeLIS.Machine.BlocksSafe
