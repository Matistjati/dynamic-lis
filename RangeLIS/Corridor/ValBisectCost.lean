module

public import RangeLIS.Corridor.ValBisect

/-!
# The steps of `paths` from the steps of one depth

A part of a larger file of the development: only what the theorems and tests of this project use, `nextSpans_cost`,
`writeMids_cost`, `cellsA_cost`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V3

open Steps

variable {C : Type}

theorem nextSpans_cost (L : List (ℕ × ℕ)) : (nextSpans L).cost = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons s L ih => simp [nextSpans, ih]; omega

theorem writeMids_cost : ∀ (L : List (ℕ × ℕ)) (ps : List Path) (res : Array Path), (writeMids L ps res).cost ≤ 2 * L.length + 1
  | [], _, _ => by simp [writeMids]
  | _ :: _, [], _ => by simp [writeMids]
  | s :: L, p :: ps, res => by
    have h := writeMids_cost L ps (res.setIfInBounds (Alg.spanMid s) p)
    simp only [writeMids, cost_bind, cost_tick, cost_writeA, val_writeA, List.length_cons]
    omega

theorem cellsA_cost {α : Type} (a : Array α) (x : α) (i : ℕ) (acc : List α) : (cellsA a x i acc).cost = i + 1 := by
  induction i generalizing acc with
  | zero => rfl
  | succ i ih => simp [cellsA, ih]; omega

end RangeLIS.Corridor.Alg.V3
