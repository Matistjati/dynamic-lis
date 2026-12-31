import RangeLIS.PaperText.SweepTrim
import RangeLIS.PaperText.YGapListGrow

/-!
# The whole array with every single insertion and deletion: programs, and the run on the array

**Paper 1, cor:single for cor:indel (b)**, first Theorem 1.1 of paper 1.  The programs are those of `YGapListDefs.lean` with the array of the sweeps (`sizeW n = O(n lg² n)` cells, `editT`) in place of the array with gaps.  Operations, lists, adversaries (`EditOk`, `IsAdvL`, `listAt`) are the same.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Sweep.Whole

open RangeLIS.PaperText Steps RangeLIS.Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.XGap (Edit readM)
open RangeLIS.PaperText.Cube
open RangeLIS.PaperText.Cube.Gap (runO runL advB opS num tm)
open RangeLIS.PaperText.Cube.GapList (up arrOf listAt IsAdvL EditOk after_mem listAt_small arrOf_ops lis_arrOf arrOf_mem)

section generic
variable {σ : Type} (U : ℕ) (B : ℕ × ℤ → σ → Steps (σ × ℕ))

/-- **One operation with its report.** -/
def editR (e : Edit) (S : SwSt × σ) : Steps ((SwSt × σ) × ℕ) := do
  tick
  let A ← editT S.1 e
  let ms ← mapL up A.2
  let s ← Gap.opS U B ms S.2
  return ((A.1, s.1), s.2)

/-- **The run**: the state and the list of the reports after `i` operations. -/
def runR (S0 : SwSt × σ) (adv : List ℕ → Edit) : ℕ → Steps ((SwSt × σ) × List ℕ)
  | 0 => return (S0, [])
  | i+1 => do
    let r ← runR S0 adv i
    let s ← editR U B (adv r.2) r.1
    return (s.1, r.2 ++ [s.2])

variable (S0 : SwSt × σ) (adv : List ℕ → Edit) (i : ℕ)

/-- The operation number `i`. -/
def ed : Edit := adv (runR U B S0 adv i).val.2

/-- **Its time.** -/
def ct : ℕ := (editR U B (ed U B S0 adv i) (runR U B S0 adv i).val.1).cost

/-- The number of its assignments to cells. -/
def mv : ℕ := (editT (runR U B S0 adv i).val.1.1 (ed U B S0 adv i)).val.2.length

end generic

variable (n : ℕ)

/-- The layout, and the array of its cells (cell `h` for position `h`, cell 0 is not used). -/
def layR (xs : List (Option ℤ)) : Steps (SwSt × Array (Option ℤ)) := do
  tick
  let G ← startW n xs
  let c ← arrW G
  let a ← toArrayL (none :: c)
  return (G, a)

/-- **Preprocessing**: the random numbers, the layout, and the structure for `sizeW n` positions. -/
noncomputable def preR (P : Whole.Parts) (U Q : ℕ) (ω : Coins (Gap.par (sizeW n) U).M Q) (xs : List (Option ℤ)) :
    Steps (Array ℕ × SwSt × WSt (Gap.par (sizeW n) U) Q (Whole.cubeScores P (Gap.par (sizeW n) U) (Gap.par_one (sizeW n) U)) (Whole.cubeDict P (Gap.par (sizeW n) U))) := do
  let g ← layR n xs
  let T ← Gap.preW P (sizeW n) U Q ω g.2
  return (T.1, g.1, T.2)

/-- The layout after `i` operations, if the reports are `r`. -/
def layAt (G0 : SwSt) (adv : List ℕ → Edit) (r : List ℕ) : ℕ → SwSt
  | 0 => G0
  | i+1 => (editT (layAt G0 adv r i) (adv (r.take i))).val.1

/-- The operations of the array, for the reports `r`. -/
def advR (G0 : SwSt) (adv : List ℕ → Edit) (r : List ℕ) : List (ℕ × Option ℤ) := (editT (layAt G0 adv r r.length) (adv r)).val.2.map up

/-! ## The layout -/

variable {n} {U : ℕ} {xs : List (Option ℤ)} {adv : List ℕ → Edit} {G0 : SwSt}

theorem holds (h0 : SHolds n xs G0) (r : List ℕ) : ∀ i, SHolds n (listAt n xs adv r i) (layAt G0 adv r i)
  | 0 => h0
  | i+1 => (editT_spec (holds h0 r i) (adv (r.take i))).1

theorem layAt_congr {r r' : List ℕ} : ∀ i, r.take i = r'.take i → layAt G0 adv r i = layAt G0 adv r' i
  | 0, _ => rfl
  | i+1, h => by
    have h1 : r.take i = r'.take i := by
      have := congrArg (List.take i) h; rwa [List.take_take, List.take_take, min_eq_left (Nat.le_succ i)] at this
    rw [layAt, layAt, layAt_congr i h1, h1]

theorem mem_cells {G : SwSt} (h : SHolds n xs G) {v : ℤ} (hv : some v ∈ cellsOf G) : some v ∈ xs := by
  rw [← XGap.mem_vals, h.vals_cells, XGap.mem_vals] at hv; exact hv

/-- The array of the cells is an array of values up to `U`. -/
theorem start_small (h0 : SHolds n xs G0) (hx : ∀ v, some v ∈ xs → |v| ≤ U) : Cube.Small (sizeW n) U (arrOf (cellsOf G0)) := fun _ v _ _ e => hx v (mem_cells h0 (arrOf_mem e))

/-- **The adversary of the array is allowed.** -/
theorem advR_ok (h0 : SHolds n xs G0) (hx : ∀ v, some v ∈ xs → |v| ≤ U) (ha : IsAdvL U adv) : Cube.IsAdvB (sizeW n) U (advR G0 adv) := by
  intro r
  have hh := holds (adv := adv) h0 r r.length
  have hs := listAt_small (n := n) hx ha r r.length
  obtain ⟨-, -, h3, h4⟩ := editT_spec hh (adv r)
  refine ⟨by rw [advR, List.length_map]; exact h4, fun a ha' => ?_⟩
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha'
  refine ⟨Nat.succ_pos _, h3 m hm, fun v hv => editT_vals hh (adv r) hs (fun i c hc w hw => ?_) (after_mem (ha r) hs) m hm v hv⟩
  have := ha r
  rcases hc with e | e <;> rw [e] at this <;> exact this w hw

/-- **The array below holds the cells.** -/
theorem cells_after (h0 : SHolds n xs G0) (r : List ℕ) : ∀ i ≤ r.length, Cube.arrAtB (arrOf (cellsOf G0)) (advR G0 adv) r i = arrOf (cellsOf (layAt G0 adv r i))
  | 0, _ => rfl
  | i+1, hi => by
    have e : (r.take i).length = i := by rw [List.length_take]; omega
    have hh := holds (adv := adv) h0 r i
    obtain ⟨-, h2, h3, -⟩ := editT_spec hh (adv (r.take i))
    have lc : layAt G0 adv (r.take i) i = layAt G0 adv r i := layAt_congr i (by rw [List.take_take, min_self])
    have h3' : ∀ m ∈ (editT (layAt G0 adv r i) (adv (r.take i))).val.2.map readM, m.1 < (cellsOf (layAt G0 adv r i)).length := fun m hm => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
      rw [hh.length_cells]; exact h3 k hk
    rw [Cube.arrAtB, cells_after h0 r i (by omega), advR, e, lc, arrOf_ops _ _ h3', h2]; rfl

/-! ## The run -/

variable {σ : Type} {B : ℕ × ℤ → σ → Steps (σ × ℕ)} {T0 : σ}

/-- **The run on the list is the run on the array.** -/
theorem simR : ∀ i, (runR U B (G0, T0) adv i).val = ((layAt G0 adv (runO U B T0 (advR G0 adv) i).val.2 i, (runO U B T0 (advR G0 adv) i).val.1), (runO U B T0 (advR G0 adv) i).val.2)
  | 0 => rfl
  | i+1 => by
    have hl : (runO U B T0 (advR G0 adv) i).val.2.length = i := (Gap.sim i).len
    have e := (Gap.runO_succ (U := U) (B := B) (T0 := T0) (adv := advR G0 adv) i).1
    have lc : ∀ x, layAt G0 adv ((runO U B T0 (advR G0 adv) i).val.2 ++ x) i = layAt G0 adv (runO U B T0 (advR G0 adv) i).val.2 i := fun x => layAt_congr i (List.take_append_of_le_length hl.ge)
    rw [e, runR]
    simp only [val_bind, val_pure, simR i, editR, val_mapL]
    rw [layAt, List.take_append_of_le_length hl.ge, List.take_of_length_le hl.le, lc]
    have a : advR G0 adv (runO U B T0 (advR G0 adv) i).val.2 = (editT (layAt G0 adv (runO U B T0 (advR G0 adv) i).val.2 i) (adv (runO U B T0 (advR G0 adv) i).val.2)).val.2.map up := by rw [advR, hl]
    rw [← a]

/-- **The reports.** -/
theorem reports_list {t : ℕ} (h0 : SHolds n xs G0) (hx : ∀ v, some v ∈ xs → |v| ≤ U) (ha : IsAdvL U adv)
    (h : ∀ m < t * sizeW n, (runL B T0 (advB U (advR G0 adv)) (t * sizeW n)).val.2[m]? =
      some (lisArr (sizeW n + 1) (arrAt (Gap.front U (arrOf (cellsOf G0))) (advB U (advR G0 adv)) (runL B T0 (advB U (advR G0 adv)) (t * sizeW n)).val.2 (m+1)))) :
    (runR U B (G0, T0) adv t).val.2.length = t ∧ ∀ i < t, (runR U B (G0, T0) adv t).val.2[i]? = some (lis (vals (listAt n xs adv (runR U B (G0, T0) adv t).val.2 (i+1)))) := by
  rw [simR]
  have hl : (runO U B T0 (advR G0 adv) t).val.2.length = t := (Gap.sim t).len
  have ok := advR_ok h0 hx ha
  have hN := le_sizeW n
  refine ⟨hl, fun i hi => ?_⟩
  have := (Gap.reports_ops (start_small h0 hx) ok h t (Gap.num_le_mul (by omega) ok _ t)).2 i hi
  have hh := holds (adv := adv) h0 (runO U B T0 (advR G0 adv) t).val.2 (i+1)
  rw [cells_after h0 _ (i+1) (by omega), ← hh.length_cells, lis_arrOf, hh.vals_cells] at this
  exact this

/-! ## The time of one operation -/

/-- **Every single operation**, if each assignment of the old program takes at most `X` steps. -/
theorem ct_le {t X : ℕ} (h0 : SHolds n xs G0) (hx : ∀ v, some v ∈ xs → |v| ≤ U) (ha : IsAdvL U adv) (hX : ∀ j < t * sizeW n, tm B T0 (advB U (advR G0 adv)) j ≤ X) {i : ℕ} (hi : i < t) :
    ct U B (G0, T0) adv i ≤ (910 * lg n ^ 4 + 1) * (X + 5) + (910 * lg n ^ 4 + 750000 * lg n ^ 6 + 2) := by
  have hh : SHolds n (listAt n xs adv (runO U B T0 (advR G0 adv) i).val.2 i) (runR U B (G0, T0) adv i).val.1.1 := by rw [simR]; exact holds h0 _ i
  have hs := Gap.sim (U := U) (B := B) (T0 := T0) (adv := advR G0 adv) i
  have hl : (runO U B T0 (advR G0 adv) i).val.2.length = i := hs.len
  have ok := advR_ok h0 hx ha
  have hN : 1 ≤ sizeW n := by have := le_sizeW n; omega
  have c := Gap.opS_cost (U := U) (B := B) (T0 := T0) (adv := advR G0 adv) (i := i) (X := X) fun j hj => hX j (by
    rw [← Gap.num_succ hs] at hj
    exact hj.trans_le ((Gap.num_le_mul hN ok _ (i+1)).trans (Nat.mul_le_mul_right _ hi)))
  have c2 := (Gap.inner_pos (U := U) (advR G0 adv (runO U B T0 (advR G0 adv) i).val.2)).2
  have em : (advR G0 adv (runO U B T0 (advR G0 adv) i).val.2).length = mv U B (G0, T0) adv i := by
    rw [mv, ed, simR, advR, hl, List.length_map]
  obtain ⟨g6, g7⟩ := editT_cost hh (ed U B (G0, T0) adv i)
  have g7 : mv U B (G0, T0) adv i ≤ 910 * lg n ^ 4 := g7
  have s2 : (runR U B (G0, T0) adv i).val.1.2 = (runO U B T0 (advR G0 adv) i).val.1 := by rw [simR]
  have e : ct U B (G0, T0) adv i = 1 + ((editT (runR U B (G0, T0) adv i).val.1.1 (ed U B (G0, T0) adv i)).cost + ((mv U B (G0, T0) adv i + 1) +
      (opS U B (advR G0 adv (runO U B T0 (advR G0 adv) i).val.2) (runO U B T0 (advR G0 adv) i).val.1).cost)) := by
    rw [ct, editR]
    simp only [cost_bind, cost_tick, cost_pure, val_mapL, cost_mapL, Nat.add_zero]
    rw [show (editT (runR U B (G0, T0) adv i).val.1.1 (ed U B (G0, T0) adv i)).val.2.map up = advR G0 adv (runO U B T0 (advR G0 adv) i).val.2 by rw [ed, simR, advR, hl], s2]; rfl
  rw [em] at c2
  have c3 := (c.trans (Nat.mul_le_mul_right (X + 5) c2)).trans (Nat.mul_le_mul_right (X + 5) (Nat.add_le_add_right g7 1))
  omega

/-- **The layout and the stored array** at the start. -/
theorem layR_spec (U : ℕ) {xs : List (Option ℤ)} (hx : xs.length ≤ n) : SHolds n xs (layR n xs).val.1 ∧
    Cells (cubePar (sizeW n) U) (arrOf (cellsOf (layR n xs).val.1)) (layR n xs).val.2 ∧ (layR n xs).cost ≤ 2300 * lg n ^ 3 * (n + 1) + 11 * sizeW n + 3 := by
  obtain ⟨h1, h2⟩ := startW_spec hx
  have hl := h1.length_cells
  have e : (layR n xs).val = ((startW n xs).val, (none :: cellsOf (startW n xs).val).toArray) := by simp only [layR, val_bind, val_pure, val_toArrayL, h2]
  rw [e]
  refine ⟨h1, ⟨?_, fun h a1 a2 => ?_⟩, ?_⟩
  · rw [List.size_toArray, List.length_cons, hl]; rfl
  · obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    have a2 : k + 1 ≤ sizeW n := a2
    have a3 : k < (cellsOf (startW n xs).val).length := by omega
    dsimp only
    rw [getElem!_pos _ _ (by rw [List.size_toArray, List.length_cons]; omega), List.getElem_toArray, List.getElem_cons_succ, arrOf, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel, List.getElem?_eq_getElem a3]; rfl
  · have a := startW_cost hx
    have b := arrW_cost h1
    simp only [layR, cost_bind, cost_tick, cost_pure, cost_toArrayL, h2, List.length_cons, hl]; omega

end RangeLIS.PaperText.Sweep.Whole
