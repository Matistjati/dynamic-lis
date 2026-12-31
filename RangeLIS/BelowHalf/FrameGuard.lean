module

public import RangeLIS.BelowHalf.FrameSpec
public import RangeLIS.BelowHalf.ScaleReal

/-!
# Range LIS with both operations below `√n`: the limits hold on every tape

No hypothesis about the terms, the words or the answers: `O` is any structure at all.

* **`index_cheap`**: with the potential `3 · credit` a phase costs at most `3 U + 4` on average and a query at most `Q + 2`, for `U = Q = K (lg n) ^ e T`.
* **`start_le`**: preprocessing of the index costs at most `2 K (lg n) ^ e N` and a polylogarithm and the slots.

The proof on paper pays each step once; Lean pays three for each step of a phase (`Guard.meterS_spec`).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open Steps WaveLIS Gap
open PivotAlg (lg)
open Scale (side)
open Guard (stopS meterS stopS_le meterS_le meterS_some)
open Odds (drawS numDraws wordBits)

variable (O : EpochOps)

/-! ### Small programs -/

theorem powS_spec (b : ℕ) : ∀ e : ℕ, (powS b e).val = b ^ e ∧ (powS b e).cost = e + 1
  | 0 => ⟨rfl, rfl⟩
  | e + 1 => by
    obtain ⟨h1, h2⟩ := powS_spec b e
    simp only [powS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, h2]
    exact ⟨(pow_succ' b e).symm, by omega⟩

theorem cellsS_spec (M : Array (Option ℕ)) : ∀ (k : ℕ) (acc : List (Option ℕ)), k ≤ M.size →
    (cellsS M k acc).val = M.toList.take k ++ acc ∧ (cellsS M k acc).cost = k + 1
  | 0, acc, _ => ⟨rfl, rfl⟩
  | k + 1, acc, h => by
    obtain ⟨h1, h2⟩ := cellsS_spec M k (M.getD k none :: acc) (by omega)
    simp only [cellsS, val_bind, cost_bind, cost_tick, h1, h2]
    refine ⟨?_, by omega⟩
    have hk : k < M.toList.length := by rw [Array.length_toList]; omega
    rw [List.take_succ_eq_append_getElem hk, List.append_assoc]
    congr 2
    have hk' : k < M.size := by omega
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk']

/-- A copy of an array. -/
theorem copy_spec (M : Array (Option ℕ)) : (toArrayL (cellsS M M.size []).val).val = M ∧
    (cellsS M M.size []).cost + (toArrayL (cellsS M M.size []).val).cost = 2 * M.size + 2 := by
  obtain ⟨h1, h2⟩ := cellsS_spec M M.size [] le_rfl
  rw [List.append_nil, ← Array.length_toList, List.take_length] at h1
  rw [Array.length_toList] at h1
  rw [val_toArrayL, cost_toArrayL, h1, h2, Array.length_toList]
  exact ⟨by simp, by omega⟩

theorem size_lg (n : ℕ) : Nat.size (n + 2) = lg n := by
  refine le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) _)) ?_
  have h : Nat.log 2 (n + 2) < Nat.size (n + 2) := Nat.lt_size.2 (Nat.pow_log_le_self 2 (by omega))
  exact h

/-! ### The limits -/

/-- The deposit of a phase and the limit of a query. -/
def cap (K e n : ℕ) : ℕ := K * lg n ^ e * T⟮side n⟯

/-- **What preprocessing makes.** -/
theorem start_val (K e a c : ℕ) (bits : List Bool) (n : ℕ) (own : Array (Option ℕ)) :
    let env := Env.std n (side n) (2 * own.size) (drawS a c n bits).val
    (startF O K e a c bits n own).val = ⟨env, cap K e n, cap K e n, own, 0, 0, (stopS (K * lg n ^ e * N⟮side n⟯) (renewS O env own)).val⟩ := by
  simp only [startF, val_bind, val_pure, (SqrtIndel.digitsS_spec _).1, size_lg, (Scale.sideS_spec n).1, (powS_spec _ _).1, (copy_spec own).1, cap, Env.std, ← pow_two, ← pow_add, Nat.reduceAdd]

/-- **Preprocessing on every tape.** -/
theorem start_le (K e a c : ℕ) (bits : List Bool) (n : ℕ) (own : Array (Option ℕ)) :
    (startF O K e a c bits n own).cost ≤ K * lg n ^ e * N⟮side n⟯ + (numDraws a c n * (wordBits n + 2) + wordBits n) + 2 * lg n + 2 * own.size + e + 50 := by
  have h1 := Odds.drawS_cost a c n bits
  have h2 := (Scale.sideS_spec n).2
  have h3 := (copy_spec own).2
  have h4 := stopS_le (K * lg n ^ e * N⟮side n⟯) (renewS O (Env.std n (side n) (2 * own.size) (drawS a c n bits).val) own)
  simp only [startF, cost_bind, cost_tick, cost_pure, (SqrtIndel.digitsS_spec _).1, (SqrtIndel.digitsS_spec _).2, size_lg, (Scale.sideS_spec n).1, (powS_spec _ _).1,
    (powS_spec _ _).2, (copy_spec own).1, ← pow_two, ← pow_add, Nat.reduceAdd]
  unfold Env.std at h4
  omega

/-- **One phase, whatever the structure does.** -/
theorem push_cheap (F : Frame O.State) (z : Phase) : (pushF O F z).val.U = F.U ∧ (pushF O F z).val.Q = F.Q ∧
    (pushF O F z).cost + 3 * (pushF O F z).val.credit ≤ 3 * F.credit + (3 * F.U + 4) := by
  have m1 := (mirS_spec F.mirror z).2
  cases hl : F.live with
  | none =>
    simp only [pushF, hl, val_bind, val_pure, cost_bind, cost_tick, cost_pure, m1, Frame.off]
    exact ⟨trivial, trivial, by omega⟩
  | some x =>
    simp only [pushF, hl, val_bind, cost_bind, cost_tick, m1]
    have h1 := meterS_le (F.credit + F.U) (O.push F.env x z.head z.fill)
    cases hr : (meterS (F.credit + F.U) (O.push F.env x z.head z.fill)).val with
    | none =>
      simp only [val_pure, cost_pure, Frame.off]
      exact ⟨trivial, trivial, by omega⟩
    | some r =>
      obtain ⟨y, v⟩ := r
      obtain ⟨-, -, h2, h3⟩ := meterS_some hr
      by_cases hE : F.age + 1 < F.env.E
      · simp only [hE, if_true, val_pure, cost_pure, h3]
        exact ⟨trivial, trivial, by omega⟩
      · have h4 := stopS_le (F.credit + F.U - v) (renewS O F.env (mirS F.mirror z).val)
        simp only [hE, if_false, val_bind, cost_bind, val_pure, cost_pure, h3]
        exact ⟨trivial, trivial, by omega⟩

/-- **One query, whatever the structure does.** -/
theorem ask_cheap (F : Frame O.State) (i j : ℕ) : (askF O F i j).cost ≤ F.Q + 2 := by
  cases hl : F.live with
  | none => simp only [askF, hl, cost_bind, cost_tick, cost_pure]; omega
  | some x =>
    have h := stopS_le F.Q (O.ask F.env x i j)
    simp only [askF, hl, cost_bind, cost_tick]
    cases (stopS F.Q (O.ask F.env x i j)).val <;> simp only [cost_pure] <;> omega

/-- **The index is cheap on every tape.** -/
theorem index_cheap (K e a c : ℕ) (bits : List Bool) (n : ℕ) : (index O K e a c).Cheap bits n (3 * cap K e n + 4) (cap K e n + 2)
    (fun _ F => Frame.U F = cap K e n ∧ Frame.Q F = cap K e n) (fun F => 3 * Frame.credit F) where
  build M _ _ := by
    change ((startF O K e a c bits n M).val.U = _ ∧ (startF O K e a c bits n M).val.Q = _) ∧ 3 * (startF O K e a c bits n M).val.credit = 0
    rw [start_val]; exact ⟨⟨rfl, rfl⟩, rfl⟩
  push f F z h _ _ := by
    obtain ⟨h1, h2, h3⟩ := push_cheap O F z
    refine ⟨⟨h1.trans h.1, h2.trans h.2⟩, ?_⟩
    rw [h.1] at h3; exact h3
  ask f F l r h _ _ := by have := ask_cheap O F (2 * l) (2 * r + 2); rw [h.2] at this; exact this

end RangeLIS.BelowHalf.Frame
