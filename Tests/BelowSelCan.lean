module

public import RangeLIS.BelowHalf.SelColdMain
public import RangeLIS.BelowHalf.SelGrid
public meta import RangeLIS.BelowHalf.SelColdMain
public meta import RangeLIS.BelowHalf.SelGrid

/-!
# Part 4, the shared cold selector: the hypotheses can hold

`legs_can`, `short_can`: one grid with a point, two sites, two names and a mark satisfies everything that `LegSel` and `ShortSel` assume, so these are not empty.
With the lemmas of `SelGrid.lean` the same holds for `SelGood` and `TwoGood`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Steps Ord WaveLIS

/-- Two names with the weight 0; the second one begins at the second site. -/
def exF : PMat := ⟨fun i z => (0 ≤ i ∧ i ≤ 1) ∧ (0 ≤ z ∧ z ≤ 1) ∧ i ≤ z, fun _ _ => 0⟩

theorem exF_names : Names 0 1 0 1 exF id where
  ok _ _ := Iff.rfl
  mono _ _ _ h _ := h
  inc i t j k h1 h2 h3 h4 := by simp only [exF] at *; omega
  rise _ _ _ _ := le_rfl

theorem exF_reads : NameReads (fun _ _ => return 0) (fun i => return i) 0 0 1 exF id := ⟨fun _ _ _ => ⟨rfl, le_rfl⟩, fun _ _ _ => ⟨rfl, le_rfl⟩⟩

theorem short_can (P : DynLIS.CubeOuter.Price) (hP : ShortSel P) : ∃ T : Steps Tree, T.cost ≤ P.unit 2 0 * 2 ∧
    Right (shortSrc (fun _ _ => return 0) (fun i => return i) (fun z x => return score [(1, 1)] (0, z) (2, x)) 0) ⟨0, 1, 0, 1, 2⟩ T.val exF (Store.part [(1, 1)] 0 2 0 1 0 2)
      (P.unit 2 0) :=
  ⟨_, hP 2 0 [(1, 1)] 0 2 0 ⟨0, 1, 0, 1, 2⟩ exF id _ _ _ (List.pairwise_singleton _ _) (by simp) (by norm_num) (by simp)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ exF_names exF_reads fun _ _ _ => ⟨rfl, le_rfl⟩⟩

theorem legs_can (P : DynLIS.CubeOuter.Price) (hP : LegSel P) : ∃ T : Steps Two, T.cost ≤ P.unit 2 0 * 2 ∧ ∃ C, C.ok 1 0 ∧
    Right ((legSrc (fun _ _ => return 0) (fun i => return i) (fun z _ => return score [(1, 1)] (0, z) (1, 1)) (fun _ x => return score [(1, 1)] (1, 1) (2, x)) (fun _ => return 1)
      0 0 0).src2 ⟨0, 1, 0, 1, 0, 0, 2⟩ T.val.one) ⟨0, 1, 0, 0, 2⟩ T.val.two C (legB [(1, 1)] 2 0 0 0 2 fun _ => (1, 1)) (P.unit 2 0) := by
  have wF : exF.Within 0 1 := fun _ _ h => h.2.1
  have wA : (legA [(1, 1)] 0 0 1 0 0 fun _ => (1, 1)).Within 0 0 := fun _ _ h => h.1.2
  obtain ⟨C, hC⟩ := exists_prod (M := legA [(1, 1)] 0 0 1 0 0 fun _ => (1, 1)) wF
  obtain ⟨D, hD⟩ := exists_prod (M := legB [(1, 1)] 2 0 0 0 2 fun _ => (1, 1)) wA
  have := hP 2 0 [(1, 1)] 0 2 0 ⟨0, 1, 0, 1, 0, 0, 2⟩ (fun _ => (1, 1)) exF id (fun _ _ => return 0) (fun i => return i) (fun z _ => return score [(1, 1)] (0, z) (1, 1))
    (fun _ x => return score [(1, 1)] (1, 1) (2, x)) (fun _ => return 1) (List.pairwise_singleton _ _) (by simp) (by simp)
    ⟨fun _ _ _ => by norm_num, fun _ _ _ _ _ => ⟨le_rfl, le_rfl⟩⟩ (by norm_num) exF_names exF_reads (fun _ _ _ => ⟨rfl, le_rfl⟩) (fun _ _ _ => ⟨rfl, le_rfl⟩)
    (fun _ _ _ => ⟨rfl, le_rfl⟩) C D hC hD
  refine ⟨_, this.1, C, (hC 1 0).1.2 ⟨1, by simp [exF], ?_⟩, this.2.1.2⟩
  simp [legA, gridMat]

/-! With the prices that were found. -/

example := short_can _ shortSel.2
example := legs_can _ legSel.2

#eval IO.println "BELOW SelCan OK"

end RangeLIS.BelowHalf.Sel
