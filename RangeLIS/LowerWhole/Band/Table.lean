module

public import RangeLIS.LowerWhole.Band.Script

/-!
# Whole-array lower bound, combinatorial core 21: the assignments for a new vector or row

`updateVec v`: writes every candidate. `move j k`: from row `j` to row `k`. `install`, `relocate`:
their effect. `vector_work`, `move_work`: at most `A·Z` and `2Z·|p_j − p_k|` assignments.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole.Block
open CellSpec
variable (b : Block) (v v' : Vector) {j k : ℤ}

def isInput : CellSpec → Bool
  | input .. => true
  | _ => false

def isChange (r s : ℤ) : CellSpec → Bool
  | slot _ i _ _ => decide (min (amount r) (amount s) < i ∧ i ≤ max (amount r) (amount s))
  | _ => false

def vectorTable := select isInput b.template
def updateVec := evaluate (b.value v 1) b.vectorTable
def move (r s : ℤ) := evaluate (b.value zeros s) (select (isChange r s) b.template)

theorem legal_vec : Legal b.template.length (b.updateVec v) := valid_table _ _ _
theorem legal_move : Legal b.template.length (b.move j k) := valid_table _ _ _

theorem install (hj : b.row j) :
    fill (b.queryArray v hj) (b.updateVec v') = b.queryArray v' hj := by
  have h : b.updateVec v' = evaluate (b.value v' j) (select isInput b.template) := by
    refine on_table _ _ _ _ ?_
    intro i hi
    cases i <;> simp only [isInput, Bool.false_eq_true] at hi
    trivial
  rw [← materialize, ← materialize, h]
  apply use_table
  intro i hi
  cases i <;> simp [isInput,value] at *

theorem relocate (hj : b.row j) (hk : b.row k) :
    fill (b.queryArray v hj) (b.move j k) = b.queryArray v hk := by
  have h : b.move j k = evaluate (b.value v k) (select (isChange j k) b.template) := by
    refine on_table _ _ _ _ ?_
    intro i hi
    cases i <;> simp only [isChange, Bool.false_eq_true] at hi
    trivial
  rw [← materialize, ← materialize, h]
  apply use_table
  intro i hi
  cases i with
  | slot z i k c =>
    simp only [isChange, decide_eq_true_eq] at hi
    simp only [value]
    split_ifs <;> first | rfl | omega
  | fixed k => rfl
  | input a z lo step => rfl

theorem vector_work : ((b.updateVec v).length : ℤ) ≤ b.A*b.bins := by
  have st (a : ℤ) : (((b.stageKeys a).filter isInput).length : ℤ) ≤ b.bins := by
    have := b.config.len_gateBins a
    simpa [stageKeys,optionKeys,runKeys,List.filter_map,Function.comp_def,isInput] using
      (show ((b.config.gateBins a).length : ℤ) ≤ b.bins from this)
  have size := len_flat (us := ints 1 b.A)
    (f := fun a => (b.stageKeys a).filter isInput) (fun a _ => st a)
  rw [len_pos (show 0 ≤ b.A by have := b.ap; omega)] at size
  have en (f : ℤ → ℤ → ℤ) : (b.stopKeys f).filter isInput = [] := by
    rw [stopKeys,List.filter_flatMap]
    apply List.flatMap_eq_nil_iff.mpr
    intro z _
    simp [List.filter_map,Function.comp_def,isInput]
  rw [updateVec,vectorTable,evaluate_select]
  simpa only [template,List.filter_append,en,List.nil_append,List.append_nil,
    List.filter_cons_of_neg (show ¬isInput (fixed b.config.cap) by simp [isInput]),List.filter_nil,
    runKeys,List.filter_map,Function.comp_def,isInput,List.filter_false,List.map_nil,
    List.filter_flatMap] using size

def change (r s : ℤ) := max (amount r) (amount s) - min (amount r) (amount s)

theorem end_work (j k : ℤ) (f : ℤ → ℤ → ℤ) :
    (((b.stopKeys f).filter (isChange j k)).length : ℤ) ≤ b.bins*change j k := by
  let c := fun i : ℤ => decide
    (min (amount j) (amount k) < i ∧ i ≤ max (amount j) (amount k))
  have size : (((ints 1 b.config.capacity).filter c).length : ℤ) ≤ change j k := by
    have sub : ((ints 1 b.config.capacity).filter c) ⊆
        ints (min (amount j) (amount k)+1) (max (amount j) (amount k)) := by
      intro i hi
      have := of_decide_eq_true (List.mem_filter.mp hi).2
      exact mem_ints.mpr (by omega)
    have := ((ord_ints 1 b.config.capacity).nodup.filter c).length_le_of_subset sub
    have := len_ints (show min (amount j) (amount k)+1 ≤ max (amount j) (amount k)+1 by omega)
    unfold change; omega
  have e : ((ints 1 b.config.Z).length : ℤ) = b.bins := len_pos (by have := b.config.zp; omega)
  rw [stopKeys,List.filter_flatMap]
  conv => rhs; rw [← e]
  apply len_flat
  intro z _
  rw [List.filter_map,List.length_map]
  exact size

theorem move_work (j k : ℤ) : ((b.move j k).length : ℤ) ≤ 2*b.bins*change j k := by
  have st (a : ℤ) : (b.stageKeys a).filter (isChange j k) = [] := by
    simp [stageKeys,runKeys,optionKeys,List.filter_map,Function.comp_def,isChange]
  have u : ((ints 1 b.A).flatMap b.stageKeys).filter (isChange j k) = [] := by
    rw [List.filter_flatMap]
    exact List.flatMap_eq_nil_iff.mpr (fun a _ => st a)
  have t : (b.runKeys 0).filter (isChange j k) = [] := by
    simp [runKeys,List.filter_map,Function.comp_def,isChange]
  have l := b.end_work j k b.config.leftKeys
  have r := b.end_work j k b.config.rightKeys
  rw [move,evaluate_select]
  simp only [template,List.filter_append,u,t,List.append_nil,
    List.filter_cons_of_neg (show ¬isChange j k (fixed b.config.cap) by simp [isChange]),
    List.filter_nil,List.length_append, Int.natCast_add]
  linarith

end RangeLIS.Lower.Whole.Block
