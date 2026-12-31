module

public import RangeLIS.LowerWhole.Band.Batch

/-!
# Whole-array lower bound, combinatorial core 23: one vector after the other

`plan v`: the request for one vector: all candidates, back to row 1, then the frames of all rows.
It does not depend on the vector before. `play_plans`: the answers to any sequence of vectors.
`plan_cost`: at most `(A + 32C)Z + 2C` assignments for one vector.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

structure Request where
  setup : Writes
  rows : List Frame

namespace Request

def run (xs : List ℤ) (q : Request) := execute (fill xs q.setup) q.rows
def cost (q : Request) := (q.setup.length : ℤ) + work q.rows

def play : List ℤ → List Request → List (List Bool)
  | _, [] => []
  | xs, q::qs =>
    let p := run xs q
    p.2 :: play p.1 qs

def writes (qs : List Request) := (qs.map cost).sum
end Request

namespace Block
open Request
variable (b : Block) (v prev : Vector) (vs ts : List Vector)

def state := b.queryArray v b.last
def plan : Request := ⟨b.updateVec v ++ b.move b.C 1, b.sweep b.C.toNat⟩
def plans := vs.map b.plan

theorem initial_size : ((b.state zeros).length : ℤ)+1 ≤ b.config.limit :=
  b.query_size zeros b.last

theorem run_plan : run (b.state prev) (b.plan v) =
    (b.state v,b.answers v b.C.toNat) := by
  have hc := b.cp
  have h : (b.C.toNat : ℤ) ≤ b.C := by omega
  have e : max (1:ℤ) b.C.toNat = b.C := by omega
  simp only [plan,run,state, fill_append, b.install prev v b.last,
    b.relocate v b.last b.first, b.run_sweep v _ h]
  rw [← b.materialize, ← b.materialize,e]

theorem play_plans : play (b.state prev) (b.plans vs) =
    vs.map (fun x => b.answers x b.C.toNat) := by
  unfold plans
  induction vs generalizing prev with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,play, b.run_plan v prev, ih]

theorem get_answer {i : ℕ} (hi : i < b.C.toNat) :
    (b.answers v b.C.toNat)[i]? = some true ↔ b.product v ((i:ℤ)+1) := by
  simp [answers,hi,b.bitAnswer_iff]

theorem plan_cost : (b.plan v).cost ≤ (b.A+32*b.C)*b.bins+2*b.C := by
  have hc := b.cp
  have cz : (b.C.toNat:ℤ) = b.C := by omega
  have zp : 1 ≤ b.bins := b.config.zp
  have ch : change b.C 1 ≤ 8*b.C := by unfold change amount; omega
  have r := (b.move_work _ _).trans (Int.mul_le_mul_of_nonneg_left ch (by omega))
  have s := b.sweep_work b.C.toNat
  rw [cz] at s
  simp only [cost,plan,List.length_append,Int.natCast_add]
  linarith [b.vector_work v]

theorem total_writes : writes (b.plans vs) ≤
    vs.length*((b.A+32*b.C)*b.bins+2*b.C) := by
  induction vs with
  | nil => simp [writes,plans]
  | cons v vs ih =>
    simp only [writes,plans,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ] at *
    linarith [b.plan_cost v]

end Block
end RangeLIS.Lower.Whole
