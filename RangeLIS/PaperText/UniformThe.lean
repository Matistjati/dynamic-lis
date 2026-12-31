import RangeLIS.PaperText.UniformGrowCube
import RangeLIS.PaperText.UniformGrow
import RangeLIS.PaperText.UniformSpace
import RangeLIS.PaperText.UniformSpaceList
import RangeLIS.PaperText.UniformStored

/-!
# Paper 1 on one page: the programs that compute their parameters

Statements only; the proofs are in the files `Uniform*.lean`. Each statement stands here in full, and Lean checks that it is the one that is proved. **A program gets the input, the random bits, and at most three natural numbers which depend on `ε`, `a`, `B` alone**; it computes every other parameter with counted steps.

| paper | here | program | numbers that it gets |
|---|---|---|---|
| thm:cube | `cube` | `preU`, `assignU` | `κ = (k, e)`, `q` |
| thm:cube-amortised | `cube_amortised` | `preA`, `assignA` | the same |
| thm:space | `space` | `spaceN`, then `spaceK`, `tapeK` | `q` |
| cor:line | `line`, `line_half` | `worstPer` | `n₀`, `r`, `p`; none |
| cor:indel (a) | `indel` | `listPer` | `n₀`, `r`, `p` |
| cor:growth | `grow_ranges`, `grow_cube`, `grow_space` | `growPer`, `famU`, `spaceFamU` | as for one length |
| cor:indel (b) | `cube_list`; `space_list` | `startU`, `stepU`; `spaceFamU` | `κ`, `q`; `q` |

thm:main and thm:worst are not here: in them `E` is an input, and `thm_main`, `thm_worst` (`BMain.lean`) give the program nothing else.

**What to read besides**: the steps (`CostModel.lean`), `lisArr`, `LISr`, `rangeLis`, `lis` (the problem, by brute force), and for the lists `Edit`, `LineBounds`, `Cheap`, `AllRight`. `κ : Price` are two natural numbers which are only proved to exist. `C` is only proved to exist for `cube`, `cube_amortised`, `cube_list` and `grow_cube`; for thm:space it is 46, and 48 for lists. The size of the stored numbers: `UniformStored.lean` (`cube_stored_uniform`, `cubeA_stored_uniform`).
-/

set_option linter.style.longLine false
set_option autoImplicit false

open Finset

namespace RangeLIS.PaperText.The

section
open RangeLIS.PaperText.Cube Steps RangeLIS.Gap Cube.Uniform Cube.GrowList
open RangeLIS.PaperText.XGap (Edit)
open DynLIS.CubeOuter (lg)

/-- **thm:cube**: with probability at least `1 - n^(-B₀)` all reports are right, preprocessing takes `K n log^C(n+U)` steps, and every single assignment `K n^(1/3) log^C(n+U)`. -/
theorem cube : ∃ (κ : Price) (C : ℕ), ∀ B0 : ℝ, 1 ≤ B0 → ∃ (q : ℕ) (K : ℝ), ∀ n U : ℕ, ∀ hn : 2 ≤ n, ∀ m : ℕ, K * Real.log n ^ 2 ≤ m →
    ∀ A, Small n U A → ∀ a, Cells (cubePar n U) A a → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Fin m → Fin 2 =>
        let pre := preU κ q U (one_le_two.trans hn) (GrowList.stream ω) a
        let run := runU pre.val adv
        ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAt A adv (run t).val.2 (i+1)))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        (∀ i < t, ((assignU pre.val.1 pre.val.2.1 (adv (run i).val.2) (run i).val.1).cost : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) ∧
        ∀ i ≤ t, RepT (cubePar n U) (rndOf (q * lg n) pre.val.2.1) (Whole.cubeScores partsT (cubePar n U) (cubePar_one n U)) (Whole.cubeDict partsT (cubePar n U)) (lgY (cubePar n U).Y)
          ((cubePar n U).trueW A adv i).1.toSkel (run i).val.1.main :=
  thm_cube_uniform

/-- **thm:cube-amortised**: the same with the first `t'` assignments together, for every `t' ≤ t`. -/
theorem cube_amortised : ∃ (κ : Price) (C : ℕ), ∀ B0 : ℝ, 1 ≤ B0 → ∃ (q : ℕ) (K : ℝ), ∀ n U : ℕ, ∀ hn : 2 ≤ n, ∀ m : ℕ, K * Real.log n ^ 2 ≤ m →
    ∀ A, Small n U A → ∀ a, Cells (cubePar n U) A a → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Fin m → Fin 2 =>
        let pre := preA κ q U (one_le_two.trans hn) (GrowList.stream ω) a
        let run := runA pre.val adv
        ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAt A adv (run t).val.2 (i+1)))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        ∀ t' ≤ t, ((run t').cost : ℝ) ≤ t' * (K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) ∧
          RepT (cubePar n U) (rndOf (q * lg n) pre.val.2.1) (Whole.cubeScores partsT (cubePar n U) (cubePar_one n U)) (Whole.cubeDict partsT (cubePar n U)) (lgY (cubePar n U).Y)
            ((cubePar n U).true A adv t').1 (run t').val.1 :=
  thm_cube_amortised_uniform

/-- **thm:cube for lists** of at most `n` places, with insertions, deletions, and operations that empty a place. -/
theorem cube_list : ∃ (κ : Price) (C : ℕ), ∀ B0 : ℝ, 1 ≤ B0 → ∃ (q : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ n U : ℕ, 2 ≤ n → ((q * lg (slotN n + 1) * bits (Gap.par (slotN n) U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    ∀ m : ℕ, q * lg (slotN n + 1) * bits (Gap.par (slotN n) U).M ≤ m →
    ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, GapList.IsAdvL U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Fin m → Fin 2 =>
        let pre := startU κ q U n (GrowList.stream ω) xs
        let assign := stepU pre.val.1
        let reports := (GapList.runS U assign pre.val.2 adv t).val.2
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (GapList.listAt n xs adv reports (i+1))))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        (∀ i < t, GapList.isSet (GapList.ed U assign pre.val.2 adv i) → (GapList.ct U assign pre.val.2 adv i : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) ∧
        ∀ t' ≤ t, ((∑ i ∈ GapList.movesTo U assign pre.val.2 adv t', GapList.ct U assign pre.val.2 adv i : ℕ) : ℝ) ≤ #(GapList.movesTo U assign pre.val.2 adv t') * (K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) :=
  thm_cube_list_uniform

/-- **cor:growth for thm:cube**: lists without a greatest length; each build computes the parameters for its length. -/
theorem grow_cube : ∃ (κ : Price) (C : ℕ), ∀ B0 : ℝ, 1 ≤ B0 → ∃ (q : ℕ) (K : ℝ), ∀ U : ℕ, let F := famU κ q U
    (∀ N, 2 ≤ N → 4 * (F.need N : ℝ) ≤ K * Real.log N ^ 2) ∧
    ∀ n, 2 ≤ n → ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, GapList.IsAdvL U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 → ∀ m : ℕ, (t + 1) * (K * Real.log (n + t) ^ 2) ≤ m →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Fin m → Fin 2 =>
        let pre := buildS F n (stream ω) xs
        let reports := (runG F U n pre.val adv t).val.2
        let bound := fun i => opB K C U n (freeAt xs adv reports i).length
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (freeAt xs adv reports (i+1))))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        (∀ i < t, GapList.isSet (ged F U n pre.val adv i) → (gct F U n pre.val adv i : ℝ) ≤ bound i) ∧
        ∀ t' ≤ t, ∑ i ∈ movesG F U n pre.val adv t', (gct F U n pre.val adv i : ℝ) ≤ ∑ i ∈ movesG F U n pre.val adv t', bound i :=
  thm_cube_grow_uniform

/-- **cor:growth for thm:space**, with the memory between and inside the operations. -/
theorem grow_space (a e : ℕ) : ∃ K : ℝ, ∀ U : ℕ, let q := 2 * (a + 1) + 8 + (a + e + 1); let F := spaceFamU U q
    (∀ N, 2 ≤ N → 4 * (F.need N : ℝ) ≤ K * Real.log N ^ 2) ∧
    ∀ n, 2 ≤ n → ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, GapList.IsAdvL U adv → ∀ t ≤ n ^ a, ∀ m : ℕ, (t + 1) * (K * Real.log (n + t) ^ 2) ≤ m →
      1 - 1 / (n : ℝ) ^ e ≤ Pr fun ω : Fin m → Fin 2 =>
        let pre := buildS F n (stream ω) xs
        let reports := (runG F U n pre.val adv t).val.2
        let state := gst F U n pre.val adv
        let len := fun i => (freeAt xs adv reports i).length
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (freeAt xs adv reports (i+1))))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ 48 ∧
        (∀ i < t, GapList.isSet (ged F U n pre.val adv i) → (gct F U n pre.val adv i : ℝ) ≤ opB K 48 U n (len i)) ∧
        (∀ t' ≤ t, ∑ i ∈ movesG F U n pre.val adv t', (gct F U n pre.val adv i : ℝ) ≤ ∑ i ∈ movesG F U n pre.val adv t', opB K 48 U n (len i)) ∧
        (∀ i ≤ t, (state i).size ≤ 2 * max n (len i) ∧ MemAt U q (2 * (state i).size) (state i).mem.2 ((state i).lay, (state i).st) (memB K 48 U n (len i) - (state i).mem.1.1.cells)) ∧
        (∀ i < t, MemIn U q (2 * (state i).size) (state i).mem.2 ((state i).lay, (state i).st) (ged F U n pre.val adv i) (gtn F U n pre.val adv i) (memB K 48 U n (len i) - (state i).mem.1.1.cells)) ∧
        ∀ i ≤ t, GapList.GapNums (max (12 * (2 * (state i).size)) (U + 1)) (state i).lay ∧ GapSpace.Sized (slotN (2 * (state i).size) + 1) (U + 1) q (state i).st :=
  thm_space_grow_uniform a e

/-- **cor:indel (b) for thm:space**: lists of at most `n` places. `MemAt`, `MemIn` are the memory between two operations and inside an operation; `room` is the bound minus the room of the stored numbers. -/
theorem space_list (a e : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n U : ℕ, 2 ≤ n → let q := 2 * (a + 1) + 8 + (a + e + 1); let F := spaceFamU U q
    (F.need n : ℝ) ≤ K * Real.log n ^ 2 ∧ ∀ m : ℕ, F.need n ≤ m →
    ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, GapList.IsAdvL U adv → ∀ t ≤ n ^ a,
      1 - 1 / (n : ℝ) ^ e ≤ Pr fun ω : Fin m → Fin 2 =>
        let pre := F.start n (fun i => stream ω i) xs
        let B := F.step n pre.val.1
        let reports := (GapList.runS U B pre.val.2 adv t).val.2
        let state := fun i => (GapList.runS U B pre.val.2 adv i).val.1
        let room := K * n * Real.log (n + U) ^ 48 - pre.val.1.1.1.cells
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (GapList.listAt n xs adv reports (i+1))))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ 48 ∧
        (∀ i < t, GapList.isSet (GapList.ed U B pre.val.2 adv i) → (GapList.ct U B pre.val.2 adv i : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ 48) ∧
        (∀ t' ≤ t, ((∑ i ∈ GapList.movesTo U B pre.val.2 adv t', GapList.ct U B pre.val.2 adv i : ℕ) : ℝ) ≤ #(GapList.movesTo U B pre.val.2 adv t') * (K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ 48)) ∧
        (∀ i ≤ t, MemAt U q n pre.val.1.2 (state i) room) ∧
        (∀ i < t, MemIn U q n pre.val.1.2 (state i) (GapList.ed U B pre.val.2 adv i) 0 room) ∧
        ∀ i ≤ t, GapList.GapNums (max (12 * n) (U + 1)) (state i).1 ∧ GapSpace.Sized (slotN n + 1) (U + 1) q (state i).2 :=
  thm_space_list_uniform a e

end

section
open RangeLIS.Headline DynLIS.CubeOuter DynLIS.Headline DirectLIS Cube.Uniform Steps

/-- **thm:space**: the bounds of thm:cube, and at most `K n log^C(n+U)` words after preprocessing and after each assignment. -/
theorem space : ∀ B : ℝ, 1 ≤ B → ∃ (q : ℕ) (K : ℝ), ∀ n : ℕ, 2 ≤ n → let k := (spaceN q n).val
    ((k.w * k.R : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    k.w = Shared.width k.T (k.T ^ 2) ∧
    ∀ U : ℕ, 1 ≤ U → ∀ a₀ : DynLIS.Arr, a₀.length = n → (∀ y, some y ∈ a₀ → |y| ≤ U) →
    ∀ policy : List ℕ → ℕ × ℤ, (∀ seen, |(policy seen).2| ≤ U) →
    ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B →
      1 - (n : ℝ) ^ (-B) ≤ prob Finset.univ fun words : Fin k.R → Fin (2 ^ k.w) =>
        let run := runK k words U a₀ policy t
        (∀ i < t, run.1[i]? = some (lis (vals (DynLIS.applyOps a₀ (played policy run.1 (i + 1)))))) ∧
        (((spaceN q n).cost + prepK k words U a₀ : ℕ) : ℝ) ≤ K * (n * Real.log (n + U) ^ 46) ∧
        (∀ x ∈ costsK k words U a₀ policy t, (x : ℝ) ≤ K * ((n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + U) ^ 46)) ∧
        ∀ s ≤ t, (((spaceN q n).cost + memK k words U a₀ policy s : ℕ) : ℝ) ≤ K * (n * Real.log (n + U) ^ 46) ∧
          Space.Recent (cubeSlow k.T (k.T ^ 2) k.R) (spaceK k) policy (tapeK k words) U a₀ s :=
  thm_space_uniform

end

section
open B

/-- **cor:line**: queries `O((n+1)^(a+ε))`, assignments `O((n+1)^(1-a+ε))`, preprocessing and space `O((n+1)^(1+ε))`; deterministic. -/
theorem line (ε : ℝ) (hε : 0 < ε) : ∃ (n₀ r : ℕ) (Q : ℝ), ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∃ p ≤ r, ∀ n : ℕ, 1 ≤ n → let S := worstPer (lineT n₀ p r) n
    ∀ (A : ℕ → Option ℤ) (us : List (ℕ × Option ℤ)), InRange n us →
    (∀ l r, 1 ≤ l → l ≤ r → r ≤ n → (S.query (S.run A us) l r).val = LISr (applyAll A us) l r ∧
      ((S.query (S.run A us) l r).cost : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (a + ε)) ∧
    (∀ b, 1 ≤ b.1 → b.1 ≤ n → (S.assignTime A us b : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 - a + ε)) ∧
    ((S.build A).cost : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 + ε) ∧ (S.space A us : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 + ε) :=
  cor_line_uniform ε hε

/-- **cor:line for `a = 1/2`**: the program gets no constants at all. -/
theorem line_half (ε : ℝ) (hε : 0 < ε) : ∃ Q : ℝ, ∀ n : ℕ, 1 ≤ n → let S := worstPer RangeLIS.Corridor.Wrap.rootPer n
    ∀ (A : ℕ → Option ℤ) (us : List (ℕ × Option ℤ)), InRange n us →
    (∀ l r, 1 ≤ l → l ≤ r → r ≤ n → (S.query (S.run A us) l r).val = LISr (applyAll A us) l r ∧ ((S.query (S.run A us) l r).cost : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 / 2 + ε)) ∧
    (∀ b, 1 ≤ b.1 → b.1 ≤ n → (S.assignTime A us b : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 / 2 + ε)) ∧
    ((S.build A).cost : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 + ε) ∧ (S.space A us : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 + ε) :=
  cor_line_half_uniform ε hε

end

section
open Steps Gap B XGap
open RangeLIS.Headline (prob)

/-- **cor:indel (a)**: cor:line for lists with insertions and deletions. -/
theorem indel : ∀ ε : ℝ, 0 < ε → ∃ (n₀ r : ℕ) (K : ℝ), ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∃ p ≤ r, ∀ n : ℕ, 1 ≤ n → let V := listPer (lineT n₀ p r) n
    ∀ xs : XGap.Arr, xs.length ≤ n → ∀ (adv : Adv Edit) (t : ℕ), let run := play V (listW n) adv t (V.start () xs).val xs []
      LineBounds V (memG (fun _ => True) (memP (lineT n₀ p r)) n) K ε a n xs run ∧
      (∀ x ∈ run, ∀ i c, x.op = .edit (.set i c) → (x.steps : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 - a + ε)) ∧
      ∀ k : ℕ, (((moveTimes run).take k).sum : ℝ) ≤ k * (K * ((n : ℝ) + 1) ^ (1 - a + ε)) :=
  cor_indel_uniform

/-- **cor:growth for ranges**: lists without a greatest length. -/
theorem grow_ranges : ∀ ε : ℝ, 0 < ε → ∃ (n₀ r : ℕ) (K : ℝ), ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∃ p ≤ r,
    ∀ (xs : XGap.Arr) (adv : Adv Edit) (t : ℕ), let V := growPer (lineT n₀ p r); let run := play V freeW adv t (V.start [] xs).val xs []
    AllRight freeW run ∧ ((V.start [] xs).cost : ℝ) ≤ K * ((xs.length : ℝ) + 1) ^ (1 + ε) ∧ Cheap Edit.moves (fun m => K * ((m : ℝ) + 1) ^ (1 - a + ε)) (fun m => K * ((m : ℝ) + 1) ^ (a + ε)) run ∧
      let qs := run.map Done.op; ∃ Z : ℕ, (Z : ℝ) ≤ K * (((dataOn freeW xs qs).length : ℝ) + 1) ^ (1 + ε) ∧ GrowPerStores (lineT n₀ p r) [] xs qs Z :=
  grow_ranges_uniform

end

end RangeLIS.PaperText.The

#print axioms RangeLIS.PaperText.The.cube
#print axioms RangeLIS.PaperText.The.cube_amortised
#print axioms RangeLIS.PaperText.The.cube_list
#print axioms RangeLIS.PaperText.The.grow_cube
#print axioms RangeLIS.PaperText.The.grow_space
#print axioms RangeLIS.PaperText.The.space
#print axioms RangeLIS.PaperText.The.space_list
#print axioms RangeLIS.PaperText.The.line
#print axioms RangeLIS.PaperText.The.line_half
#print axioms RangeLIS.PaperText.The.indel
#print axioms RangeLIS.PaperText.The.grow_ranges
