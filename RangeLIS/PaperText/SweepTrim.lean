import RangeLIS.PaperText.SweepOnce

/-!
# One operation, with at most one assignment for each position

**Paper:** `lem:sweeps`: every operation is `O(Lg⁴)` assignments, "at most one for each position".  `editT` is `editW`, and then `onceS` (`SweepOnce.lean`) keeps the last assignment for each position.  So all positions are different, and there are at most `N` of them.

`editT_spec` is the counterpart of `XGap.editG_cells`; `editT_nodup` says that the positions are different.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.XGap (Edit code decode cell readM vals_cell decode_codes decode_code)

def editT (G : SwSt) (e : Edit) : Steps (SwSt × Moves) := do
  let r ← editW G e
  let s ← szS G.p G.p.h
  let d ← Uni.logT s s
  let w ← onceS (d + 1) r.2
  return (r.1, w)

variable {n : ℕ} {xs : List (Option ℤ)} {G : SwSt}

theorem SHolds.sz (h : SHolds n xs G) : G.p.sz G.p.h = sizeW n := by rw [h.par]; rfl

theorem editT_val (h : SHolds n xs G) (e : Edit) : (editT G e).val.1 = (editW G e).val.1 := rfl

theorem editT_ms (h : SHolds n xs G) (e : Edit) : (editT G e).val.2 = (onceS (Nat.log 2 (sizeW n) + 1) (editW G e).val.2).val := by
  have p := le_sizeW n
  simp only [editT, val_bind, val_pure, szS_val, h.sz, (Uni.logT_spec (sizeW n) (sizeW n) (by omega)).1]

/-- What `onceS` does here. -/
theorem editT_once (h : SHolds n xs G) (e : Edit) : opsApply (cellsOf G) ((editT G e).val.2.map readM) = opsApply (cellsOf G) ((editW G e).val.2.map readM) ∧
    ((editT G e).val.2.map Prod.fst).Nodup ∧ ∀ m ∈ (editT G e).val.2, m ∈ (editW G e).val.2 := by
  rw [editT_ms h]
  refine onceS_spec ?_ fun m hm => ?_
  · rw [h.length_cells]; exact (Nat.lt_pow_succ_log_self (by norm_num) _).le
  · rw [h.length_cells]; exact (editW_spec h e).2.2 m hm

/-- **At most one assignment for each position.** -/
theorem editT_nodup (h : SHolds n xs G) (e : Edit) : ((editT G e).val.2.map Prod.fst).Nodup := (editT_once h e).2.1

/-- The records of the list have a property that `0` and all codes of contents have. -/
theorem SHolds.allR {V : ℤ → Prop} (h : SHolds n xs G) (h0 : V 0) (hx : ∀ c ∈ xs, V (code c)) : AllR V G.p.h G.t := by
  rw [allR_iff, h.recs]
  intro z hz
  rcases List.mem_cons.1 hz with rfl | hz
  · exact h0
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz; exact hx c hc

theorem editW_wr {V : ℤ → Prop} (h0 : V 0) (h : AllR V G.p.h G.t) (e : Edit) (he : ∀ c, (∃ i, e = .ins i c ∨ e = .set i c) → V (code c)) : Wr V (editW G e).val.2 := by
  cases e with
  | ins i c =>
    simp only [editW, val_bind]
    split_ifs
    · exact (ins_wr h0 (he c ⟨i, .inl rfl⟩) false h 0).2
    · exact Wr.nil
  | del i =>
    simp only [editW, val_bind]
    split_ifs
    · exact (sub_wr h0 (fun _ h => by cases h) h 0).2.2
    · exact Wr.nil
  | set i c =>
    simp only [editW, val_bind]
    split_ifs
    · exact (sub_wr h0 (fun v hv => by cases hv; exact he c ⟨i, .inr rfl⟩) h 0).2.2
    · exact Wr.nil

theorem decode_zero : decode 0 = none := rfl

/-- **One operation.** -/
theorem editT_spec (h : SHolds n xs G) (e : Edit) : let R := (editT G e).val
    SHolds n (e.after n xs) R.1 ∧ opsApply (cellsOf G) (R.2.map readM) = cellsOf R.1 ∧ (∀ m ∈ R.2, m.1 < sizeW n) ∧ R.2.length ≤ sizeW n := by
  obtain ⟨a1, a2, a3⟩ := editW_spec h e
  obtain ⟨b1, b2, b3⟩ := editT_once h e
  have lt : ∀ m ∈ (editT G e).val.2, m.1 < sizeW n := fun m hm => a3 m (b3 m hm)
  refine ⟨a1, b1.trans a2, lt, ?_⟩
  have c := (b2.subperm (l₂ := List.range (sizeW n)) fun k hk => by obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hk; exact List.mem_range.2 (lt m hm)).length_le
  rwa [List.length_map, List.length_range] at c

/-- **The values** that are written are in the new list or in the old one. -/
theorem editT_vals (h : SHolds n xs G) (e : Edit) {U : ℕ} (hx : ∀ v, some v ∈ xs → |v| ≤ U) (he : ∀ i c, (e = .ins i c ∨ e = .set i c) → ∀ v, c = some v → |v| ≤ U)
    (_ : ∀ v, some v ∈ e.after n xs → |v| ≤ U) : ∀ m ∈ (editT G e).val.2, ∀ v, (readM m).2 = some v → |v| ≤ U := by
  let V : ℤ → Prop := fun z => ∀ v, decode z = some v → |v| ≤ U
  have h0 : V 0 := fun v hv => by rw [decode_zero] at hv; cases hv
  have hc : ∀ c : Option ℤ, (∀ v, c = some v → |v| ≤ U) → V (code c) := fun c h v hv => h v (by rwa [decode_code] at hv)
  have key : Wr V (editT G e).val.2 := fun m hm =>
    editW_wr h0 (h.allR h0 fun c hcx => hc c fun v hv => hx v (hv ▸ hcx)) e (fun c ⟨i, hi⟩ => hc c (he i c hi)) m ((editT_once h e).2.2 m hm)
  intro m hm v hv
  rcases hz : m.2 with _ | z
  · rw [readM, hz] at hv; cases hv
  · rw [readM, hz] at hv; exact key m hm z hz v hv

/-- `N ≤ 768 lg² n (n+1)`, so a position has at most `3 lg n + 10` digits. -/
theorem digits (n : ℕ) : Nat.log 2 (sizeW n) + 1 ≤ 3 * lg n + 10 := by
  refine Nat.log_lt_of_lt_pow (by have := le_sizeW n; omega) ?_
  have a : n + 1 < 2 ^ lg n := by have := Nat.lt_pow_succ_log_self one_lt_two (n + 2); rw [lg]; omega
  have b : lg n ^ 2 ≤ 2 ^ (2 * lg n) := by rw [Nat.mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
  have c : 1 ≤ 768 * lg n ^ 2 := Nat.mul_pos (by norm_num) (Nat.pow_pos (by have := two_le_lg n; omega))
  calc sizeW n ≤ 768 * lg n ^ 2 * (n + 1) := sizeW_le n
    _ < 768 * lg n ^ 2 * 2 ^ lg n := Nat.mul_lt_mul_of_pos_left a c
    _ ≤ 2 ^ 10 * 2 ^ (2 * lg n) * 2 ^ lg n := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) b)
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega

/-- **Every single operation** takes `O(lg⁶ n)` steps and makes `O(lg⁴ n)` assignments. -/
theorem editT_cost (h : SHolds n xs G) (e : Edit) : (editT G e).cost ≤ 750000 * lg n ^ 6 ∧ (editT G e).val.2.length ≤ 910 * lg n ^ 4 := by
  obtain ⟨a1, a2⟩ := editW_cost h e
  have s := h.small
  have l2 := s.l2
  have hh := s.h
  have p := le_sizeW n
  have dg := digits n
  obtain ⟨g1, g2⟩ := Uni.logT_spec (sizeW n) (sizeW n) (by omega)
  obtain ⟨o1, o2⟩ := onceS_cost (Nat.log 2 (sizeW n) + 1) (editW G e).val.2
  refine ⟨?_, by rw [editT_ms h]; exact o2.trans a2⟩
  have c : (editT G e).cost = (editW G e).cost + (G.p.h + 1 + ((Uni.logT (sizeW n) (sizeW n)).cost + (onceS (Nat.log 2 (sizeW n) + 1) (editW G e).val.2).cost)) := by
    simp only [editT, val_bind, cost_bind, cost_pure, szS_val, szS_cost, h.sz, g1, Nat.add_zero]
  have q : 3 * (Nat.log 2 (sizeW n) + 1) + 2 ≤ 13 * lg n ^ 2 := by nlinarith
  have w : (3 * (Nat.log 2 (sizeW n) + 1) + 2) * (editW G e).val.2.length ≤ 11830 * lg n ^ 6 := by
    calc _ ≤ 13 * lg n ^ 2 * (910 * lg n ^ 4) := Nat.mul_le_mul q a2
      _ = _ := by ring
  have e1 := s.up (show 1 ≤ 6 by norm_num)
  rw [pow_one] at e1
  omega

end RangeLIS.PaperText.Sweep
