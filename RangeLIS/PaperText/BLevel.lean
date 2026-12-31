import RangeLIS.PaperText.BContract

set_option linter.style.longLine false

/-!
# What the counting lemmas of the library need at one node

`W6.Ctx` (library) collects the contracts at a level together with bounds `K`, `M`, `D`, `F` for the running time. The numbers of undecided boxes and of
parts do not depend on these bounds, so for one given node and one given list they may be as large as we like (`exists_ctx`).
-/

namespace RangeLIS.PaperText.B

open RangeLIS.Corridor RangeLIS.Corridor.Alg

/-- `u'` of Section 17 of paper 1: "Let `u'` be this number for the level of its children, or `u' = u_0` if the node is a leaf." -/
def uc : ℕ → ℕ
  | 0 => u 0
  | j + 1 => u j
theorem uc_eq (j : ℕ) : uc j = aC j := by
  cases j with
  | zero => rfl
  | succ j => exact u_eq j
/-- "If the node is not a leaf, then `u = 4u' + 4`." -/
theorem u_of_uc (j : ℕ) : u (j + 1) = 4 * uc (j + 1) + 4 := rfl
/-- "For a leaf this is `16d = 8ud`. For the other levels it is `(u+4)d ≤ 2ud`." -/
theorem uc_bound (j d : ℕ) : (4 * uc j + 8) * d ≤ 8 * u j * d := by
  refine Nat.mul_le_mul_right d ?_
  cases j with
  | zero => decide
  | succ j => have := two_le_u j; simp only [uc, u]; omega

theorem exists_ctx {n j : ℕ} {b : Blk j} {v : Alg.View} (h : Is n j b v) (m : ℕ) :
    ∃ K M D F, W6.Ctx n K M D (uc j) F (IsF n K M j) (lvlAt n j) ∧ IsF n K M j b v ∧ m ≤ 2 ^ (D - 2) := by
  obtain ⟨K₀, M₀, hF⟩ := exists_isF n j b v h
  set K := max K₀ 1
  set M := max M₀ 1
  set D := 12 + 6 * lg n + n + m + 2 * (4 * aC j + 8) * M + 2 * (4 * aC (j - 1) + 8) * M with hD
  have big : ∀ m, m ≤ D - 2 → m ≤ 2 ^ (D - 2) := fun m hm => hm.trans (Nat.lt_two_pow_self).le
  have hp : ParOK n K M D := ⟨le_max_right _ _, by omega, by omega, big _ (by omega)⟩
  rw [uc_eq]
  cases j with
  | zero =>
    have hV : LvlGood n (LeafF n M) (lvlLeaf n) := (leafStmt factsStmt runsAlgStmt jobStmt n).1.mono fun _ _ h => h.1
    have cV := (leafCostStmt jobCostStmt n K M D hp).1
    exact ⟨K, M, D, _, ⟨hp, big _ (by omega), fun _ _ h => h.2, hV, bisectStmt factsStmt _ n _ _ hV, cV, bisectCostStmt _ n K M D _ _ _ _ hp hV cV⟩,
      hF _ _ (le_max_left _ _) (le_max_left _ _), big _ (by omega)⟩
  | succ j =>
    have hG : OpsGood n (IsF n K M j) (ops n j) := opsF_good opsStmt j
    have hs := sweepStmt factsStmt kidsStmt jobStmt _ n _ _ hG
    have hV : LvlGood n (NodeF n K M (IsF n K M j)) (lvlNode (ops n j) n) :=
      ⟨fun _ _ h => h.1.1, fun b v h => hs.1 b v h.1, fun b v h => hs.2 b v h.1,
        fun b v h => nodeCertsStmt factsStmt kidsStmt _ n _ _ hG.screen b v h.1⟩
    have cO := opsCostStmt n K M D hp j (big _ (by simp only [Nat.add_sub_cancel] at hD; omega))
    have cV := nodeCostStmt jobCostStmt _ n K M D _ _ _ _ hp (IsF.diff j) hG cO
    exact ⟨K, M, D, _, ⟨hp, big _ (by omega), fun _ _ h => h.2.2, hV, bisectStmt factsStmt _ n _ _ hV, cV, bisectCostStmt _ n K M D _ _ _ _ hp hV cV⟩,
      hF _ _ (le_max_left _ _) (le_max_left _ _), big _ (by omega)⟩

end RangeLIS.PaperText.B
