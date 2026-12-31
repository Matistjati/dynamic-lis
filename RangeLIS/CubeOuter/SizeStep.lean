module

public import RangeLIS.CubeOuter.SizeChain
public import RangeLIS.CubeOuter.SlowRun

/-!
# The chain of blocks: preprocessing, and one assignment

`start_fine`, `assign_fine`: `ChainFine` holds for the present array after preprocessing and after every assignment, on every tape. The bound for a value
that is written is a hypothesis; an assignment to a position outside the array changes nothing.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Words

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open O7 (bd readS findS moveS Blocks blockOf strip Jump.real mem_points filter_ext bd_cell)
open Slow (Row Item Stage Job Slot Chain applyS makeS roundsS orderS outerS innerS share cellsOf passS eventS leaveS lastS assignS blocksS startS)
open RangeLIS.SqrtAlg (getD_set_eq' getD_set_ne' replayS)

variable {β : Type} {M R T N b : ℕ} {O : Blocks β M R} {F : ℕ → Grid → ℕ → β → Prop} (C : Clocked O T N b F) {E d k : ℕ}
  {ω : Tape (Shared.Scale M) R} {a a' : Arr} {g : Chain β} (hd : M ≤ 2 ^ d) (hM : 1 ≤ M) (hT : 4 ≤ T)

theorem Okay.set (h : Okay N b a) (x : ℕ) {o : Option ℤ} (ho : ∀ v ∈ o, |v| ≤ b) : Okay N b (a.set x o) := by
  refine ⟨by rw [List.length_set]; exact h.len, fun v hv => ?_⟩
  have mem : ∀ {u : Arr}, v ∈ DynLIS.vals u ↔ some v ∈ u := by intro u; simp [DynLIS.vals]
  rcases List.mem_or_eq_of_mem_set (mem.1 hv) with q | q
  · exact h.vals v (mem.2 q)
  · exact ho v q.symm

/-- The changed cell is a change of the strip of its block. -/
theorem edit_strip {l r : ℤ} {z : Point} {add : Bool} (hz : z ∈ points (if add then a' else a) ∧
    (points (if add then a' else a)).erase z = points (if add then a else a')) (h1 : l < z.1) (h2 : z.1 ≤ r) :
    Edit add (strip a l r) (strip a' l r) z l r := by
  have key : ∀ {u u' : Arr}, z ∈ points u' → (points u').erase z = points u → Grew (strip u l r) (strip u' l r) z l r := fun {u u'} m e =>
    ⟨(point_sorted u' 0).filter _, List.mem_filter.2 ⟨m, decide_eq_true ⟨h1, h2⟩⟩, by unfold strip; rw [← e, List.erase_filter], h1, h2⟩
  cases add
  · exact key hz.1 hz.2
  · exact key hz.1 hz.2

include C hd hM hT in
/-- **One event.** -/
theorem event_chain (ha' : Okay N b a') (hl : a.length = N) (h : ChainFine F T M N b d E a g) {x : ℕ} {v : ℤ} (hx : x < N)
    (hv : |v| ≤ b) {add : Bool} (ea : a' = a.set x (if add then some v else none)) (hz : ((x : ℤ), v) ∈ points (if add then a' else a) ∧
      (points (if add then a' else a)).erase ((x : ℤ), v) = points (if add then a else a')) :
    ChainFine F T M N b d E a' (eventS O T ω g add x v).val := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hsz : g.cells.size = N := by rw [h3]; simpa using hl
  have cells : g.cells.setIfInBounds x (if add then some v else none) = a'.toArray := by rw [h3, ea]; simp
  have far : ∀ j s, j ≠ x / M → g.slots.getD j none = some s → SlotFine F T M N b d a' j s := fun j s hj hs => by
    rw [ea]; exact slot_far hM hx hj (h5 j s hs)
  obtain ⟨b1, b2⟩ := bd_cell hM hx
  cases hs : g.slots.getD (x / M) none with
  | none =>
    simp only [eventS, hs, h1, h2, val_bind, val_writeA, val_pure]
    exact ⟨rfl, rfl, cells, h4, fun j s hj => far j s (by rintro rfl; rw [hs] at hj; exact absurd hj (by simp)) hj⟩
  | some s =>
    have hs' := h5 _ s hs
    have low := Nat.div_mul_le_self x M
    have high : x < x / M * M + M := by have := Nat.lt_div_mul_add (a := x) (show 0 < M by omega); omega
    have hr : Row.Is d (Slow.putS (if add then some v else none) s.row (x - x / M * M)).val (x / M * M) (cellsOf a' ((x / M + 1) * M)) := by
      have := (Slow.putS_ok (if add then some v else none) d s.row _ (x - x / M * M) hs'.row (by omega)).1
      rw [ea, Slow.cellsOf_set (by omega) (by rw [Nat.add_one_mul]; exact high)]
      rwa [Nat.add_sub_cancel' low] at this
    obtain ⟨e1, e2⟩ := inner_fine (O := O) (E := E) (ω := ω) C hd hT ha' hs' (h4 (x / M)) hx hv (edit_strip hz b1 b2) hr
    have p := pass_fine (E := E) C add (N / M + 1 - x / M) (x / M + 1) _ g.tails _ e2 h4 (SlotsFine.set far e1)
    simp only [eventS, hsz, hs, h1, h2, val_bind, val_writeA, val_pure]
    exact ⟨rfl, rfl, cells, p.1, p.2⟩

include C hd hM hT in
/-- **One assignment**: `ChainFine` for the new array. -/
theorem assign_fine (ha : Okay N b a) (h : ChainFine F T M N b d E a g) (op : Op) (hv : |op.2| ≤ b) :
    ChainFine F T M N b d E (DirectLIS.apply a op) (assignS O T ω g op).val.1 := by
  obtain ⟨x, v⟩ := op
  simp only at hv
  have hsz : g.cells.size = N := by rw [h.cells]; simpa using ha.len
  by_cases hx : x < N
  · have leave : ChainFine F T M N b d E (clear a x) (leaveS O T ω g x).val := by
      have cell : g.cells.getD x none = present a x := by
        rw [h.cells, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
        unfold present
        cases a[x]? <;> rfl
      cases hp : present a x with
      | none =>
        simp only [leaveS, cell, hp, val_pure]
        rw [absent hp]; exact h
      | some u =>
        obtain ⟨p1, p2⟩ := point_before hp
        simp only [leaveS, cell, hp]
        exact event_chain C hd hM hT (ha.set x (by simp)) ha.len h hx (ha.vals u (O7.value_mem p1)) (add := false) rfl ⟨p1, p2⟩
    have k1 : Okay N b (clear a x) := ha.set x (by simp)
    have e : DirectLIS.apply a (x, v) = (clear a x).set x (some v) := by simp [DirectLIS.apply, assign, clear]
    have hz := point_after (a := clear a x) (i := x) (by rw [k1.len]; exact hx) v
    rw [show clear (clear a x) x = clear a x by simp [clear]] at hz
    simp only [assignS, hsz, hx, ↓reduceIte, val_bind, val_pure]
    rw [e]
    exact event_chain C hd hM hT (k1.set x (by simpa using hv)) k1.len leave hx hv (add := true) rfl hz
  · have e : DirectLIS.apply a (x, v) = a := List.set_eq_of_length_le (by rw [ha.len]; omega)
    simp only [assignS, hsz, hx, ↓reduceIte, val_bind, val_pure]
    rw [e]; exact h

/-! ### Preprocessing -/

include C hd hT in
theorem blocks_fine (ha : Okay N b a) : ∀ (cnt k : ℕ) (t : Ordnode ℤ), Tails b t → let r := (blocksS O ω b d (2 ^ d) a.toArray cnt k t).val
    (∀ x ∈ r, Tails b x.2) ∧ ∀ j s, (r.map Prod.fst)[j]? = some (some s) → SlotFine F T M N b d a (k + j) s
  | 0, _, _, _ => ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ h => by simp [blocksS] at h⟩
  | cnt + 1, k, t, ht => by
    have hs : a.toArray.size = N := by simpa using ha.len
    obtain ⟨w1, _⟩ := Slow.rowS_ok a ((k + 1) * M) d (k * M)
    have hp := Slow.row_points hd w1
    rw [ha.len] at hp
    have vs : ∀ v ∈ (strip a (bd N M k) (bd N M (k + 1))).map Prod.snd, |v| ≤ b := fun v hv => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hv
      exact ha.vals _ (O7.value_mem (List.mem_filter.1 hz).1)
    have t' := replay_tails _ [] ht vs
    obtain ⟨r1, r2⟩ := blocks_fine ha cnt (k + 1) _ t'
    have new : SlotFine F T M N b d a k ⟨((blockOf O N b k).build ω (readS t) (strip a (bd N M k) (bd N M (k + 1)))).val,
        (Slow.rowS a.toArray ((k + 1) * M) d (2 ^ d) (k * M)).val, 0, orderS O ω N b k (Slow.rowS a.toArray ((k + 1) * M) d (2 ^ d) (k * M)).val t⟩ :=
      ⟨w1, by simp only; omega, C.mono (C.build k a ω _ ha.len ha.vals) (Nat.zero_le _), order_fine C hd ha t w1⟩
    simp only [blocksS, val_bind, val_mapL, val_pure, hs, hp]
    refine ⟨fun x hx => ?_, fun j s hj => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact t'
      · exact r1 x hx
    · cases j with
      | zero => obtain rfl : _ = s := by simpa using hj
                exact new
      | succ j => rw [show k + (j + 1) = k + 1 + j by omega]; exact r2 j s (by simpa using hj)

include C hT in
/-- **Preprocessing**, for every price of the budget. -/
theorem start_fine (ha : Okay N b a) (Q : Price) (c : ℕ) :
    ChainFine F T M N b (Slow.height M) (Slow.budgetS Q (N + M + b + 3) R c).val a (startS O Q c b ω a).val := by
  have hs : a.toArray.size = N := by simpa using ha.len
  obtain ⟨v1, _⟩ := RangeLIS.SqrtAlg.log2S_spec M
  obtain ⟨w1, _⟩ := Slow.powS_ok 2 (Nat.log 2 M + 1)
  obtain ⟨r1, r2⟩ := blocks_fine (O := O) (ω := ω) C (d := Slow.height M) (Nat.lt_pow_succ_log_self (by norm_num) M).le hT ha (N / M + 1) 0 .nil (tails_nil b)
  simp only [startS, val_bind, val_toArrayL, val_mapL, val_pure, hs, v1, w1]
  unfold Slow.height at *
  refine ⟨rfl, rfl, rfl, fun j => ?_, fun j s hj => ?_⟩
  · rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
    cases j with
    | zero => exact tails_nil b
    | succ j =>
      rw [List.getElem?_cons_succ, List.getElem?_map]
      cases e : (blocksS O ω b (Nat.log 2 M + 1) (2 ^ (Nat.log 2 M + 1)) a.toArray (N / M + 1) 0 .nil).val[j]? with
      | none => exact tails_nil b
      | some x => exact r1 x (List.mem_of_getElem? e)
  · rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray] at hj
    rw [← Nat.zero_add j]
    refine r2 j s ?_
    cases e : ((blocksS O ω b (Nat.log 2 M + 1) (2 ^ (Nat.log 2 M + 1)) a.toArray (N / M + 1) 0 .nil).val.map Prod.fst)[j]? with
    | none => rw [e] at hj; simp at hj
    | some x => rw [e] at hj; simpa using hj

end DynLIS.CubeOuter.Words
