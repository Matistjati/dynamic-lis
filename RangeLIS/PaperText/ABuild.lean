import RangeLIS.PaperText.ASelector
import RangeLIS.Corridor.CostBuild
import RangeLIS.Corridor.ValTreeRoot

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 12 of paper 1, "The tree": (eq:height) and `lem:build`

* `levelSize`, `eq_height`: the number of nodes on a level, and the height of the tree
* `lem_build_index`: what the library's builder `Corridor.Alg.buildK` makes is the index of the text
* `lem_build`: and it takes `O((n+1) K L⁴)` time
-/

namespace RangeLIS.PaperText

open Corridor (lg)
open Corridor.Alg Corridor.Alg.V7

/-! ### The numbers of the text -/

/-- `ℓ = ⌊log₂(L+2)⌋ + 1`. -/
def ell (n : ℕ) : ℕ := Nat.log 2 (LL n + 2) + 1

/-- `log₂ K = ⌈√(L ℓ)⌉`. -/
noncomputable def expK (n : ℕ) : ℕ := ⌈Real.sqrt (LL n * ell n)⌉₊

/-- "Let `K = 2^⌈√(L ℓ)⌉`." -/
noncomputable def fanK (n : ℕ) : ℕ := 2 ^ expK n

/-- The number of nodes on level `i` of a tree with `N` leaves: "We group the leaves from left to right into groups of `K`, the last
of which may be smaller, and make a node for each group. We do the same with the new nodes, and so on". -/
def levelSize (K N : ℕ) : ℕ → ℕ
  | 0 => N
  | i + 1 => (levelSize K N i + K - 1) / K

theorem expK_pos (n : ℕ) : 1 ≤ expK n := by
  have h : 0 < Real.sqrt (LL n * ell n) := Real.sqrt_pos.2 (by unfold LL ell; positivity)
  exact Nat.ceil_pos.2 h

theorem two_le_fanK (n : ℕ) : 2 ≤ fanK n := by
  calc 2 = 2 ^ 1 := rfl
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (expK_pos n)

/-- "level `J-1` has more than `K` nodes, and all but the last have exactly `K^{J-1}` leaves below them": if level `i` has `q` nodes,
then there are more than `(q-1) K^i` leaves. -/
theorem levelSize_lt {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) : ∀ i, 1 ≤ levelSize K N i ∧ (levelSize K N i - 1) * K ^ i < N
  | 0 => by simp only [levelSize, pow_zero, mul_one]; omega
  | i + 1 => by
    obtain ⟨h1, h2⟩ := levelSize_lt hK hN i
    have e : levelSize K N (i + 1) = (levelSize K N i - 1) / K + 1 := by
      rw [levelSize, show levelSize K N i + K - 1 = levelSize K N i - 1 + K by omega, Nat.add_div_right _ (by omega)]
    refine ⟨by rw [e]; exact Nat.le_add_left 1 _, ?_⟩
    rw [e, Nat.add_sub_cancel, pow_succ', ← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) h2

/-- **(eq:height)**: "`J √(L ℓ) ≤ J log₂ K ≤ L`, which is also true for `J = 0`", where `J` is "the level of the children of the root",
the first level with at most `K` nodes, for a snapshot with `m ≤ n` cells and so `2m+1` leaves. Difference: none. -/
theorem eq_height (n m : ℕ) (hm : m ≤ n) (J : ℕ) (hJ : IsLeast {i | levelSize (fanK n) (2 * m + 1) i ≤ fanK n} J) :
    (J : ℝ) * Real.sqrt (LL n * ell n) ≤ J * Real.logb 2 (fanK n) ∧ (J : ℝ) * Real.logb 2 (fanK n) ≤ LL n := by
  have e : Real.logb 2 (fanK n) = expK n := by
    rw [fanK]; push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [e]
  refine ⟨mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _), ?_⟩
  rcases J with _ | i
  · simp
  · have h1 : fanK n < levelSize (fanK n) (2 * m + 1) i := by
      by_contra h
      have := hJ.2 (show i ∈ {i | _} from not_lt.1 h)
      omega
    have h2 := (levelSize_lt (K := fanK n) (N := 2 * m + 1) (by have := two_le_fanK n; omega) (by omega) i).2
    have h3 : fanK n ^ (i + 1) ≤ 2 * m := by
      rw [pow_succ']
      have : fanK n * fanK n ^ i ≤ (levelSize (fanK n) (2 * m + 1) i - 1) * fanK n ^ i := Nat.mul_le_mul_right _ (by omega)
      omega
    have h4 : 2 ^ (expK n * (i + 1)) < 2 ^ (LL n + 1) := by
      have : n + 2 < 2 ^ LL n := Corridor.lt_two_pow_lg n
      rw [pow_mul, pow_succ 2 (LL n)]
      exact lt_of_le_of_lt h3 (by omega)
    have h5 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h4
    have h6 : (i + 1) * expK n ≤ LL n := by rw [Nat.mul_comm]; omega
    exact_mod_cast h6

/-- So "there are `J+2 ≤ L+2` levels". -/
theorem levels_le (n m : ℕ) (hm : m ≤ n) (J : ℕ) (hJ : IsLeast {i | levelSize (fanK n) (2 * m + 1) i ≤ fanK n} J) : J + 2 ≤ LL n + 2 := by
  have h := (eq_height n m hm J hJ).2
  have e : (1 : ℝ) ≤ Real.logb 2 (fanK n) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by have := two_le_fanK n; positivity), Real.rpow_one]
    exact_mod_cast two_le_fanK n
  have : (J : ℝ) ≤ LL n := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) e) h
  have : J ≤ LL n := by exact_mod_cast this
  omega

/-! ### The library's tree is the tree of the text -/

/-- The library groups in the same way. -/
theorem levelSize_eq (K N : ℕ) : ∀ i, levelSize K N i = (W8.up K)^[i] N
  | 0 => rfl
  | i + 1 => by rw [levelSize, levelSize_eq K N i, Function.iterate_succ_apply']; rfl

/-- The library stops at the first level with at most `K` nodes. -/
theorem heightS_isLeast {K : ℕ} (hK : 2 ≤ K) (N : ℕ) : IsLeast {i | levelSize K N i ≤ K} (heightS K N N).val := by
  refine ⟨by simp only [Set.mem_ofPred_eq, levelSize_eq]; exact W8.heightS_stop hK N N le_rfl, fun i hi => ?_⟩
  have key : ∀ (fuel m i : ℕ), (W8.up K)^[i] m ≤ K → (heightS K fuel m).val ≤ i := by
    intro fuel
    induction fuel with
    | zero => intro m i _; exact Nat.zero_le _
    | succ fuel ih =>
      intro m i h
      rw [W8.val_heightS]
      split_ifs with h0
      · exact Nat.zero_le _
      · rcases i with _ | i
        · exact absurd h h0
        · exact Nat.succ_le_succ (ih _ i h)
  exact key N N i (by rw [← levelSize_eq]; exact hi)

/-- The number that the library computes is the `K` of the text. -/
theorem fanout_eq (n : ℕ) : (fanout n).val = fanK n := by
  rw [(fanoutStmt n).1, fanK]
  congr 1
  have h1 := Corridor.two_le_lg n
  have h2 := Corridor.two_le_lg (lg n)
  have h3 : 1 ≤ lg n * lg (lg n) := Nat.mul_pos (by omega) (by omega)
  have e : (LL n : ℝ) * ell n = ((lg n * lg (lg n) : ℕ) : ℝ) := by push_cast; rfl
  have hs := Nat.sqrt_le' (lg n * lg (lg n) - 1)
  have hs' := Nat.lt_succ_sqrt' (lg n * lg (lg n) - 1)
  symm
  rw [expK, e, Nat.ceil_eq_iff (Nat.succ_ne_zero _), Nat.succ_sub_one]
  constructor
  · refine Real.lt_sqrt_of_sq_lt ?_
    exact_mod_cast (by omega : Nat.sqrt (lg n * lg (lg n) - 1) ^ 2 < lg n * lg (lg n))
  · refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast (by simp only [Nat.succ_eq_add_one] at hs'; omega :
      lg n * lg (lg n) ≤ (Nat.sqrt (lg n * lg (lg n) - 1) + 1) ^ 2)

/-- **The index of Section "The tree"** as the library builds it (`Corridor.Alg.buildK`), for an array `a` with `n` positions (here
from `0`; the height of the cell at position `i` is `i+1`). With `m` cells and `S` the result:
1. `S.j` is the level `J` of the children of the root: the first level with at most `K` nodes;
2. the words of the leaves are "alternately *gaps* and *cells*", the cells in the order of their keys;
3. `Shell` for the root (no siblings), and `BodyOK` for everything below: at every node `v`, in both directions, `ker` is the structure
   of `lem:static` for `w_v` and `sel` the selector of `lem:selector` for `w_v` and `w_v⁺` (`Shell.ker`, `Shell.sel`);
4. no node has more than `K` children (`FanB`). That the groups have *exactly* `K` members except the last, and that level `i` has
   `levelSize K (2m+1) i` nodes, is `build_shape` in `ABuildShape.lean`.

Difference to the text: a leaf also holds its present word with its structure. Proved from `V7.buildK_spec`, `W8.buildK_fan`. -/
theorem lem_build_index (K : ℕ) (hK : 2 ≤ K) (a : RangeLIS.Arr) :
    let S := (buildK K a).val
    let m := (srt a).length
    m ≤ a.length ∧ ((srt a).map RangeLIS.key).Pairwise (· < ·) ∧
    IsLeast {i | levelSize K (2 * m + 1) i ≤ K} S.j ∧
    leafB (S.j + 1) S.root.body = gaps (srt a) ∧ (gaps (srt a)).length = 2 * m + 1 ∧
    Shell a.length (leafB (S.j + 1)) S.root [] [] ∧ BodyOK a.length (S.j + 1) S.root.body ∧
    W8.FanB K (S.j + 1) S.root.body := by
  intro S m
  obtain ⟨-, -, -, h4, h5, h6⟩ := buildK_spec (by omega : 1 ≤ K) a
  have hm : (cellPts a.toArray 0 a.toArray.size).val.length = m := by
    have e : (cellPts a.toArray 0 a.length).val = pts a 0 (a.length - 1) := by rw [cellPts_val, cellList_all]
    have e' : (srt a).Perm (pts a 0 (a.length - 1)) := List.perm_insertionSort _ _
    exact (congrArg List.length e).trans e'.length_eq.symm
  have hj : S.j = (heightS K (2 * m + 1) (2 * m + 1)).val := by
    rw [← hm]; rfl
  refine ⟨?_, ks_lt a, ?_, h6, length_gaps _, h4, h5, W8.buildK_fan hK a⟩
  · rw [← hm]; exact BlockCapCost.cellPts_length_le a.toArray a.toArray.size 0
  · rw [hj]; exact heightS_isLeast hK _

/-! ### The time -/

/-- The parts of the build with `m ≤ n` cells: every level costs `O((n+1) K L³)`, and there are `J+2` levels. -/
theorem build_parts {n K m : ℕ} (hK : 2 ≤ K) (hm : m ≤ n) (ps : List RangeLIS.Pt) (hp : ps.length = m)
    (hj : (heightS K (2 * m + 1) (2 * m + 1)).val ≤ lg n) :
    let H := heightS K (2 * m + 1) (2 * m + 1)
    let bs := level n K H.val (leaves n ps).val
    6 * (n + 1) + (4 * n * lg n + 1) + (leaves n ps).cost + H.cost + bs.cost + (nodePre n bs.val).cost + (mkRoot n (nodePre n bs.val).val).cost ≤
      (lg n + 2) * (10 * (W8.qq n * ((K + 1) * (n + 1)))) := by
  intro H bs
  have hK1 : 1 ≤ K := by omega
  have k1 : W8.keysOf (leaves n ps).val ≤ n := by rw [W8.keysOf_leaves, hp]; exact hm
  have k2 : (leaves n ps).val.length ≤ 2 * n + 1 := by rw [W8.length_leaves, hp]; omega
  have k3 : W8.keysOf bs.val = m := by rw [W8.keysOf, W8.words_level hK1]; exact (W8.keysOf_leaves n ps).trans hp
  have k4 : bs.val.length ≤ K := by
    rw [W8.length_level hK1, W8.length_leaves, hp]; exact W8.heightS_stop hK _ _ le_rfl
  have c1 := W8.cost_leaves n ps
  have c2 := W8.cost_heightS K (2 * m + 1) (2 * m + 1)
  have c3 := W8.cost_level hK1 k1 k2 H.val
  have c4 : (nodePre n bs.val).cost ≤ (K + 1) * (3 * (W8.qq n * (n + 1))) := by
    refine (W8.cost_nodePre bs.val (k3.trans_le hm)).trans ?_
    rw [k3]; gcongr
  have c5 := W8.cost_mkRoot (n := n) (nodePre n bs.val).val (by rw [W8.word_nodePre]; exact k3.trans_le hm)
  set X := W8.qq n * ((K + 1) * (n + 1)) with hX
  have q0 := W8.qq_ge n
  have x1 : 3 * (W8.qq n * (n + 1)) ≤ X := by
    have : 3 * (W8.qq n * (n + 1)) = W8.qq n * (3 * (n + 1)) := by ring
    rw [this, hX]; gcongr; omega
  have x2 : (K + 1) * (3 * (W8.qq n * (n + 1))) = 3 * X := by rw [hX]; ring
  have x3 : (ps.length + 1) * (11 * W8.qq n) ≤ 4 * X := by
    calc _ ≤ (n + 1) * (11 * W8.qq n) := by rw [hp]; gcongr
      _ ≤ 4 * (3 * (W8.qq n * (n + 1))) := Nat.le.intro (k := (n + 1) * W8.qq n) (by ring)
      _ ≤ _ := Nat.mul_le_mul_left _ x1
  have x4 : 2400 * (n + 1) ≤ X := (Nat.mul_le_mul_right _ q0).trans (by omega)
  have x5 : 4 * n * lg n ≤ 2 * X := by
    have h1 : lg n ≤ W8.qq n := by
      have : lg n ^ 1 ≤ lg n ^ 3 := Nat.pow_le_pow_right (by have := Corridor.two_le_lg n; omega) (by norm_num)
      rw [pow_one] at this; unfold W8.qq Corridor.cF; omega
    calc 4 * n * lg n ≤ 4 * n * W8.qq n := by gcongr
      _ ≤ 2 * (3 * (W8.qq n * (n + 1))) := Nat.le.intro (k := 2 * n * W8.qq n + 6 * W8.qq n) (by ring)
      _ ≤ 2 * X := Nat.mul_le_mul_left _ x1
  have x6 : (H.val + 2) * (10 * X) ≤ (lg n + 2) * (10 * X) := Nat.mul_le_mul_right _ (Nat.add_le_add_right hj 2)
  rw [add_mul] at x6
  refine le_trans ?_ x6
  change H.cost ≤ _ at c2
  change bs.cost ≤ _ at c3
  omega

/-- **`lem:build`** (Section "Selectors"). "The index of a snapshot is built in `O((n+1) K L⁴)` time."

`Corridor.Alg.build` computes `K` and calls `buildK`, whose result is the index by `lem_build_index`. Difference: the constant is
explicit, and a time is a number of steps of the library's cost model. The library itself states a weaker bound
(`Corridor.Alg.buildCostStmt`, with `L⁶`); this one is proved here from its lemmas on the single parts (`W8.cost_level`,
`W8.cost_nodePre`, …) and `levels_le`. -/
theorem lem_build (a : RangeLIS.Arr) :
    (Corridor.Alg.build a).val = (buildK (fanK a.length) a).val ∧
    (Corridor.Alg.build a).cost ≤ 13000 * ((a.length + 1) * fanK a.length * LL a.length ^ 4) := by
  set n := a.length with hn
  have hK := two_le_fanK n
  obtain ⟨hm, -, hJ, -⟩ := lem_build_index (fanK n) hK a
  have hs : a.toArray.size = n := rfl
  have hm' := BlockCapCost.cellPts_length_le a.toArray a.toArray.size 0
  have hj : (heightS (fanK n) (2 * (cellPts a.toArray 0 a.toArray.size).val.length + 1)
      (2 * (cellPts a.toArray 0 a.toArray.size).val.length + 1)).val ≤ lg n := by
    have := levels_le n _ hm' _ (heightS_isLeast hK _)
    rw [LL_eq] at this; omega
  have h := build_parts (n := a.toArray.size) hK hm' (msort keyLe (cellPts a.toArray 0 a.toArray.size).val.length
    (cellPts a.toArray 0 a.toArray.size).val).1 (msort_length _ _ _) hj
  have h2 := W8.cost_sort hm' (cellPts a.toArray 0 a.toArray.size).val rfl
  have h3 : (buildK (fanK n) a).cost ≤ (lg n + 2) * (10 * (W8.qq n * ((fanK n + 1) * (n + 1)))) := by
    refine le_trans ?_ h
    simp only [buildK, Steps.cost_bind, Steps.cost_tick, Steps.cost_pure, Steps.cost_toArrayL, Steps.val_toArrayL, BlockCapCost.cellPts_cost,
      Steps.cost_lenL, Steps.val_lenL, Steps.val_mapL, Steps.cost_mapL, Steps.cost_ofPair, Steps.val_ofPair, List.length_map, msort_length]
    omega
  have h4 := (fanoutStmt n).2
  have e : (Corridor.Alg.build a).val = (buildK (fanK n) a).val := by
    rw [← fanout_eq]; simp only [Corridor.Alg.build, Steps.val_bind, Steps.val_lenL, hn]
  have e' : (Corridor.Alg.build a).cost = 1 + ((n + 1) + ((fanout n).cost + (buildK (fanK n) a).cost)) := by
    rw [← fanout_eq]
    simp only [Corridor.Alg.build, Steps.cost_bind, Steps.cost_tick, Steps.val_lenL, Steps.cost_lenL, hn]
  refine ⟨e, ?_⟩
  rw [e', LL_eq]
  have l2 := Corridor.two_le_lg n
  set l := lg n
  set K := fanK n
  -- `Y = (n+1) K l⁴`
  have a1 : (l + 2) * (10 * (W8.qq n * ((K + 1) * (n + 1)))) ≤ 12000 * ((n + 1) * K * l ^ 4) := by
    calc _ ≤ (2 * l) * (10 * (W8.qq n * ((2 * K) * (n + 1)))) := by gcongr <;> omega
      _ = _ := by unfold W8.qq Corridor.cF; ring
  have a2 : Corridor.cF * l ^ 2 * (n + 1) ≤ 300 * ((n + 1) * K * l ^ 4) := by
    calc Corridor.cF * l ^ 2 * (n + 1) = 300 * ((n + 1) * 1 * l ^ 2) := by unfold Corridor.cF; ring
      _ ≤ _ := by
        have : l ^ 2 ≤ l ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        gcongr; omega
  have a3 : (n + 1) ≤ (n + 1) * K * l ^ 4 := by
    calc n + 1 = (n + 1) * 1 * 1 := by ring
      _ ≤ _ := by
        have : 1 ≤ l ^ 4 := Nat.one_le_pow _ _ (by omega)
        gcongr; omega
  omega

end RangeLIS.PaperText
