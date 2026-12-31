import RangeLIS.PaperText.XGapSize
import RangeLIS.PaperText.XGapLine
import RangeLIS.Corridor.SizeList

/-!
# The numbers that the deterministic program for lists stores (paper 1)

**`cor_indel_sized`**, the program of `cor_indel`: `O(log n)` bits after polynomially many requests, by `stored_poly`, and also after each assignment that the next operation makes.  What "all numbers" means, and what is left out, is written in `XGapSize.lean` and `SizeList.lean`.
Also left out: what a snapshot that is not finished has made so far.  It is stored between two operations (`Corridor/SizeMain.lean`).
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.PivotAlg (lg)

theorem state_after (V : Dyn Unit Arr (ℕ × Option ℤ)) : ∀ (rs : List (Op (ℕ × Option ℤ))) (σ : V.State), stateOn V σ rs = (editsOf rs).foldl (fun σ o => (V.edit σ o).val) σ
  | [], _ => rfl
  | .edit e :: rs, σ => state_after V rs (V.edit σ e).val
  | .ask _ _ :: rs, σ => state_after V rs σ

theorem edits_length {ε : Type} : ∀ qs : List (Op ε), (editsOf qs).length ≤ qs.length
  | [] => le_rfl
  | .edit _ :: qs => Nat.succ_le_succ (edits_length qs)
  | .ask _ _ :: qs => (edits_length qs).trans (Nat.le_succ _)

theorem mem_edits {ε : Type} {e : ε} {qs : List (Op ε)} (h : e ∈ editsOf qs) : .edit e ∈ qs := by
  obtain ⟨q, hq, he⟩ := List.mem_filterMap.1 h
  cases q with
  | edit d => cases he; exact hq
  | ask l r => cases he

/-- `(2 (n+2)^c) (5 lg² n + 1) ≤ (N+2)^(c+4)` for `N ≥ 2 n`. -/
theorem count_le {n N c k : ℕ} (hn : 1 ≤ n) (hN : 2 * n ≤ N) (hk : k ≤ (n + 2) ^ c) : (k + 1) * (5 * lg n ^ 2 + 1) ≤ (N + 2) ^ (c + 4) := by
  have h1 : lg n ≤ N + 2 := (lg_le n).trans (by omega)
  have h2 : lg n ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (n + 2) ^ c ≤ (N + 2) ^ c := Nat.pow_le_pow_left (by omega) c
  have h4 : 1 ≤ (N + 2) ^ c := Nat.one_le_pow _ _ (by omega)
  have h5 : 16 ≤ (N + 2) ^ 2 := (by norm_num : 16 = 4 ^ 2).trans_le (Nat.pow_le_pow_left (by omega) 2)
  have h6 : 5 * lg n ^ 2 + 1 ≤ 6 * (N + 2) ^ 2 := by omega
  calc (k + 1) * (5 * lg n ^ 2 + 1) ≤ (2 * (N + 2) ^ c) * (6 * (N + 2) ^ 2) := Nat.mul_le_mul (by omega) h6
    _ = 12 * ((N + 2) ^ c * (N + 2) ^ 2) := by ring
    _ ≤ (N + 2) ^ 2 * ((N + 2) ^ c * (N + 2) ^ 2) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- **The numbers of the program of `cor_indel`**, `O(log n)` bits: after at most `(n+2)^c` requests, and during the next operation `e'`. -/
theorem cor_indel_sized (c : ℕ) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) {n : ℕ} (hn : 1 ≤ n) {xs : Arr} (hx : xs.length ≤ n) (qs : List (Op Edit)) (hq : qs.length ≤ (n + 2) ^ c) :
    let E := ⌈((slotN n : ℝ) + 1) ^ a⌉₊; let V := listWorst E n; let σ : GapSt × (worV E).State := stateOn V (V.start () xs).val qs; let M := 2 ^ ((157 + c) * lg (slotN n))
    LayoutSmall (12 * n) (dataOn (listW n) xs qs) σ.1 ∧ Corridor.Words.state M M M M M σ.2 ∧
      ∀ (e' : Edit) (ms : Moves), ms <+: (editG σ.1 e').val.2 → Corridor.Words.state M M M M M (movesV (worV E) σ.2 ms).val := by
  intro E V σ M
  have g := (startG_spec hn hx).1
  have g3 := (startG_spec hn hx).2.2.1
  have hv : Vals (fun _ => True) xs := fun _ _ => trivial
  have hold := (data_gap qs _ xs g).1
  obtain ⟨ok, len⟩ := downs_facts qs g hv (all_ok qs)
  have hN := slotN_ge n
  have b1 : (1 : ℝ) ≤ (slotN n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (slotN n)]
  have E1 : 1 ≤ E := Nat.ceil_pos.2 (by positivity)
  have E2 : E ≤ (slotN n + 2) ^ (c + 4) := by
    refine le_trans (b := slotN n + 1) (Nat.ceil_le.2 ?_) ((by omega : slotN n + 1 ≤ slotN n + 2).trans (Nat.le_self_pow (by omega) _))
    rw [Nat.cast_succ]
    exact (Real.rpow_le_rpow_of_exponent_le b1 h1).trans_eq (Real.rpow_one _)
  have at' : ∀ rs : List (Op (ℕ × Option ℤ)), (∀ q ∈ rs, CellsOk (fun _ => True) (slotN n) q) → rs.length ≤ (qs.length + 1) * (5 * lg n ^ 2 + 1) →
      Corridor.Words.state M M M M M (stateOn (worV E) ((worV E).start () (cellsOf (startG n xs).val)).val rs) := fun rs hrs hl => by
    rw [state_after]
    have := Corridor.Sizes.stored_poly (c + 4) (cellsOf (startG n xs).val) g.length_cells E1 E2 (per := Corridor.Wrap.fixed E) rfl (editsOf rs) (fun o ho => by
      have h2 := (hrs _ (mem_edits ho)).1
      exact h2.le.trans ((by omega : slotN n ≤ slotN n + 2).trans (Nat.le_self_pow (by omega) _))) ((edits_length rs).trans (hl.trans (count_le hn hN hq)))
    rw [show 153 + (c + 4) = 157 + c by omega] at this
    exact this
  have st : (V.start () xs).val = ((startG n xs).val, ((worV E).start () (cellsOf (startG n xs).val)).val) := (gap_start (worV E) hn hx ()).1
  have hσ : σ = (layG (startG n xs).val qs, stateOn (worV E) ((worV E).start () (cellsOf (startG n xs).val)).val (downs (startG n xs).val qs)) := by
    change stateOn V (V.start () xs).val qs = _
    rw [st]; exact state_gap (worV E) qs _ _
  rw [g3, Nat.zero_add] at len
  rw [hσ]
  refine ⟨layout_small hn hold, at' _ ok (by rw [Nat.add_mul]; omega), fun e' ms hm => ?_⟩
  obtain ⟨-, -, a3, -, a5, -⟩ := editG_cells hold e'
  rw [List.length_map] at a5
  have l2 : ms.length ≤ (editG (layG (startG n xs).val qs) e').val.2.length := hm.length_le
  have e2 : (movesV (worV E) (stateOn (worV E) ((worV E).start () (cellsOf (startG n xs).val)).val (downs (startG n xs).val qs)) ms).val = stateOn (worV E) ((worV E).start () (cellsOf (startG n xs).val)).val (downs (startG n xs).val qs ++ sends ms) := by
    rw [stateOn_append, state_sends]
  change Corridor.Words.state M M M M M (movesV (worV E) (stateOn (worV E) ((worV E).start () (cellsOf (startG n xs).val)).val (downs (startG n xs).val qs)) ms).val
  rw [e2]
  refine at' _ (fun q hq' => ?_) ?_
  · rcases List.mem_append.1 hq' with c | c
    · exact ok q c
    · obtain ⟨m', hm'', rfl⟩ := List.mem_map.1 c
      exact ⟨(a3 _ (List.mem_map_of_mem (f := readM) (hm.subset hm''))).1, fun _ _ => trivial⟩
  · rw [List.length_append, sends, List.length_map, Nat.add_mul, Nat.one_mul]; omega

end RangeLIS.PaperText.XGap
