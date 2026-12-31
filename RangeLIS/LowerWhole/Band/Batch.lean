module

public import RangeLIS.LowerWhole.Band.Table

/-!
# Whole-array lower bound, combinatorial core 22: one row after the other

`Frame`: some assignments, then one length is read and compared with a threshold. The last two
assignments of a frame lower the final sentinel by one and restore it, so the last assignment
before a length is read always changes the array (`Frame.actual`). `sweep`: the frames for the
rows `1, …, C`. `run_sweep`: they give the bits of the product.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole
open RangeLIS

structure Frame where
  edits : Writes
  pos : ℕ
  key : ℤ
  threshold : ℤ

def Frame.script (r : Frame) : Writes :=
  r.edits ++ [(r.pos,r.key-1),(r.pos,r.key)]

def Frame.Valid (r : Frame) (n : ℕ) := Legal n r.edits ∧ r.pos < n

def execute : List ℤ → List Frame → List ℤ × List Bool
  | xs, [] => (xs,[])
  | xs, r::rs =>
    let ys := fill xs r.script
    let out := execute ys rs
    (out.1, decide (r.threshold ≤ (lis ys : ℤ)) :: out.2)

theorem exec_append (xs : List ℤ) (rs ss : List Frame) :
    execute xs (rs++ss) =
      let a := execute xs rs
      let b := execute a.1 ss
      (b.1, a.2++b.2) := by
  induction rs generalizing xs with
  | nil => simp [execute]
  | cons r rs ih => simp only [List.cons_append, execute, ih]

def work (rows : List Frame) : ℤ :=
  (rows.map fun r => (r.script.length : ℤ)).sum

theorem work_append (rs ss : List Frame) : work (rs++ss) = work rs + work ss := by
  rw [work,List.map_append,List.sum_append]; rfl

namespace Block
variable (b : Block) (v : Vector) {j k : ℤ}
theorem first : b.row 1 := ⟨le_rfl,b.cp⟩
theorem last : b.row b.C := ⟨b.cp,le_rfl⟩
theorem size_same (hj : b.row j) : (b.queryArray v hj).length = b.template.length := by
  rw [← materialize,List.length_map]

def step (j k : ℤ) : Frame :=
  ⟨b.move j k, b.template.length-1, b.config.cap, b.target k⟩

theorem step_valid (j k : ℤ) : (b.step j k).Valid b.template.length := by
  refine ⟨b.legal_move, ?_⟩
  simp only [step,template,List.length_append,List.length_cons,List.length_nil]
  omega

theorem step_fill (hj : b.row j) (hk : b.row k) :
    fill (b.queryArray v hj) (b.step j k).script = b.queryArray v hk := by
  rw [Frame.script, fill_append]
  change fill (fill (b.queryArray v hj) (b.move j k))
    [(b.template.length-1,b.config.cap-1),(b.template.length-1,b.config.cap)] = _
  rw [b.relocate v hj hk, ← b.size_same v hk,queryArray,Data.paidArray]
  simp only [List.length_append,List.length_cons,List.length_nil, Nat.add_sub_cancel,
    fill, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]
  rfl

def bitAnswer (k : ℤ) := (ints 1 b.A).any fun a =>
  (ints 1 b.B).any fun r => b.M k a r && v a r

theorem bitAnswer_iff (k : ℤ) : b.bitAnswer v k ↔ b.product v k := by
  simp only [bitAnswer,List.any_eq_true,mem_ints,Bool.and_eq_true,product,real]
  constructor
  · rintro ⟨a,⟨a1,a2⟩,r,⟨r1,r2⟩,x,y⟩
    exact ⟨a,r,⟨a1,a2,r1,r2⟩,x,y⟩
  · rintro ⟨a,r,⟨a1,a2,r1,r2⟩,x,y⟩
    exact ⟨a,⟨a1,a2⟩,r,⟨r1,r2⟩,x,y⟩

theorem step_run (hj : b.row j) (hk : b.row k) :
    execute (b.queryArray v hj) [b.step j k] = (b.queryArray v hk,[b.bitAnswer v k]) := by
  have h : decide (b.target k ≤ (lis (b.queryArray v hk) : ℤ)) = b.bitAnswer v k := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,b.bitAnswer_iff, b.query_iff v hk]
  simp only [execute, b.step_fill v hj hk]
  exact congrArg (fun z => (b.queryArray v hk,[z])) h

def sweep : ℕ → List Frame
  | 0 => []
  | n+1 => sweep n ++ [b.step (max 1 n) (n+1)]

def answers (n : ℕ) := (List.range n).map (fun i : ℕ => b.bitAnswer v ((i:ℤ)+1))

theorem sweep_count (n : ℕ) : (b.sweep n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sweep,ih]

theorem sweep_work (n : ℕ) : work (b.sweep n) ≤ n*(16*b.bins+2) := by
  induction n with
  | zero => simp [sweep,work]
  | succ n ih =>
    have h : change (max 1 n) ((n:ℤ)+1) ≤ 8 := by unfold change amount; omega
    have zp : 1 ≤ b.bins := b.config.zp
    have g := (b.move_work _ _).trans (Int.mul_le_mul_of_nonneg_left h (by omega))
    rw [sweep, work_append]
    simp only [work,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Frame.script,
      step,List.length_append,List.length_cons,List.length_nil,Int.natCast_succ] at *
    linarith

theorem within {n : ℕ} (hn : (n : ℤ) ≤ b.C) : b.row (max 1 n) :=
  by have := b.cp; unfold row; omega

theorem run_sweep (n : ℕ) (hn : (n : ℤ) ≤ b.C) :
    execute (b.queryArray v b.first) (b.sweep n) =
      (b.queryArray v (b.within hn),b.answers v n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : (n:ℤ) ≤ b.C := by omega
    have hk : b.row ((n:ℤ)+1) := by unfold row; omega
    have e : max (1:ℤ) n.succ = (n:ℤ)+1 := by omega
    have he : b.queryArray v (b.within hn) = b.queryArray v hk := by
      rw [← b.materialize, ← b.materialize,e]
    rw [sweep, exec_append, ih hn',he]
    simp only [b.step_run v (b.within hn') hk, answers,List.range_succ,List.map_append,
      List.map_cons,List.map_nil]

end Block
end RangeLIS.Lower.Whole
