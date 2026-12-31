import RangeLIS.PaperText.YGapListSim

/-!
# The time of operations on a list

`ct i` is the time of the operation number `i` (from 0), `mv i` the number of its assignments to cells. An operation that only gives a place a new content (`isSet`) has at most one, and does not change what the layout has saved (`credit`). So insertions and deletions pay for themselves: together at most `5 lg² n` assignments for
each, however many other operations are between them (`mv_sum`).
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube.GapList

open RangeLIS.PaperText Steps RangeLIS.Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.XGap (Edit editG Holds cellsOf credit)
open RangeLIS.PaperText.Cube.Gap (runO runL advB opS num tm)

/-- The operations that insert and delete nothing: they assign to a place, or empty it. -/
def isSet : Edit → Prop
  | .set _ _ => True
  | _ => False

instance : DecidablePred isSet := fun e => by cases e <;> unfold isSet <;> infer_instance

section
variable {σ : Type} (U : ℕ) (B : ℕ × ℤ → σ → Steps (σ × ℕ)) (S0 : GapSt × σ) (adv : List ℕ → Edit) (i : ℕ)

/-- The operation number `i`. -/
def ed : Edit := adv (runS U B S0 adv i).val.2

/-- Its time. -/
def ct : ℕ := (editS U B (ed U B S0 adv i) (runS U B S0 adv i).val.1).cost

/-- The number of its assignments to cells. -/
def mv : ℕ := (editG (runS U B S0 adv i).val.1.1 (ed U B S0 adv i)).val.2.length
end

variable {n U : ℕ} {xs : List (Option ℤ)} {adv : List ℕ → Edit} {G0 : GapSt} {σ : Type} {B : ℕ × ℤ → σ → Steps (σ × ℕ)} {T0 : σ}

theorem credit_set {ys : List (Option ℤ)} {G : GapSt} (h : Holds n ys G) {e : Edit} (he : isSet e) : credit n (editG G e).val.1 = credit n G ∧ (editG G e).val.2.length ≤ 1 := by
  cases e with
  | ins i c => exact he.elim
  | del i => exact he.elim
  | set i c =>
    refine ⟨?_, XGap.setG_one G i c⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    by_cases hi : i < G.lay.cnt
    · have := (XGap.setLay_spec (XGap.code c) 0 i h5 hi).2.2.2.2.1
      simp only [editG, val_bind, hi, if_true, h2, h4, val_pure, credit, this]
    · simp only [editG, val_bind, hi, if_false, val_pure]

theorem runS_holds (h0 : Holds n xs G0) (i : ℕ) : Holds n (listAt n xs adv (runS U B (G0, T0) adv i).val.2 i) (runS U B (G0, T0) adv i).val.1.1 := by
  rw [simL]; exact holds h0 _ i

theorem runS_next (i : ℕ) : (runS U B (G0, T0) adv (i+1)).val.1.1 = (editG (runS U B (G0, T0) adv i).val.1.1 (ed U B (G0, T0) adv i)).val.1 ∧
    (runS U B (G0, T0) adv (i+1)).cost = (runS U B (G0, T0) adv i).cost + ct U B (G0, T0) adv i := by
  rw [runS]; exact ⟨rfl, rfl⟩

/-- **The time of one operation** that makes `mv i` assignments, if each assignment of the old program takes at most `X` steps. -/
theorem ct_le {t X : ℕ} (hn : 1 ≤ n) (h0 : Holds n xs G0) (hx : ∀ v, some v ∈ xs → |v| ≤ U) (ha : IsAdvL U adv) (hX : ∀ j < t * slotN n, tm B T0 (advB U (advL G0 adv)) j ≤ X) {i : ℕ} (hi : i < t) :
    ct U B (G0, T0) adv i ≤ (mv U B (G0, T0) adv i + 1) * (X + 5) + (17 * mv U B (G0, T0) adv i + 4 * lg n + 6) := by
  have hh := runS_holds (U := U) (B := B) (T0 := T0) (adv := adv) h0 i
  have hs := Gap.sim (U := U) (B := B) (T0 := T0) (adv := advL G0 adv) i
  have hl : (runO U B T0 (advL G0 adv) i).val.2.length = i := hs.len
  have ok := advL_ok h0 hx ha
  have hN : 1 ≤ slotN n := by have := (fits n).cap; have h2 : n ≤ slotN n := this.trans (by rw [slotN, Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)); omega
  have c := Gap.opS_cost (U := U) (B := B) (T0 := T0) (adv := advL G0 adv) (i := i) (X := X) fun j hj => hX j (by
    rw [← Gap.num_succ hs] at hj
    exact hj.trans_le ((Gap.num_le_mul hN ok _ (i+1)).trans (Nat.mul_le_mul_right _ hi)))
  have c2 := (Gap.inner_pos (U := U) (advL G0 adv (runO U B T0 (advL G0 adv) i).val.2)).2
  have em : (advL G0 adv (runO U B T0 (advL G0 adv) i).val.2).length = mv U B (G0, T0) adv i := by
    rw [mv, ed, simL, advL, hl, List.length_map]
  obtain ⟨-, -, -, -, -, g6⟩ := XGap.editG_cells hh (ed U B (G0, T0) adv i)
  rw [List.length_map] at g6
  have s2 : (runS U B (G0, T0) adv i).val.1.2 = (runO U B T0 (advL G0 adv) i).val.1 := by rw [simL]
  have e : ct U B (G0, T0) adv i = 1 + ((editG (runS U B (G0, T0) adv i).val.1.1 (ed U B (G0, T0) adv i)).cost + ((mv U B (G0, T0) adv i + 1) +
      (opS U B (advL G0 adv (runO U B T0 (advL G0 adv) i).val.2) (runO U B T0 (advL G0 adv) i).val.1).cost)) := by
    rw [ct, editS]
    simp only [cost_bind, cost_tick, cost_pure, val_mapL, cost_mapL, Nat.add_zero]
    rw [show (editG (runS U B (G0, T0) adv i).val.1.1 (ed U B (G0, T0) adv i)).val.2.map up = advL G0 adv (runO U B T0 (advL G0 adv) i).val.2 by rw [ed, simL, advL, hl], s2]; rfl
  rw [em] at c2
  have c3 := c.trans (Nat.mul_le_mul_right (X + 5) c2)
  change _ ≤ 16 * mv U B (G0, T0) adv i + 4 * lg n + 4 at g6
  omega

/-- **An operation that inserts and deletes nothing.** -/
theorem set_cost {t X : ℕ} (hn : 1 ≤ n) (h0 : Holds n xs G0) (hx : ∀ v, some v ∈ xs → |v| ≤ U) (ha : IsAdvL U adv) (hX : ∀ j < t * slotN n, tm B T0 (advB U (advL G0 adv)) j ≤ X) {i : ℕ} (hi : i < t)
    (hs : isSet (ed U B (G0, T0) adv i)) : ct U B (G0, T0) adv i ≤ 2 * (X + 5) + 4 * lg n + 23 := by
  have h1 := ct_le hn h0 hx ha hX hi
  have h2 : mv U B (G0, T0) adv i ≤ 1 := (credit_set (runS_holds h0 i) hs).2
  have h3 := Nat.mul_le_mul_right (X + 5) (Nat.succ_le_succ h2)
  rw [Nat.succ_eq_add_one] at h3
  omega

/-- The insertions and deletions among the first `t'` operations. -/
def movesTo (U : ℕ) (B : ℕ × ℤ → σ → Steps (σ × ℕ)) (S0 : GapSt × σ) (adv : List ℕ → Edit) (t' : ℕ) : Finset ℕ := (range t').filter fun i => ¬ isSet (ed U B S0 adv i)

/-- **The assignments of insertions and deletions.** -/
theorem mv_sum (h0 : Holds n xs G0) (hc : credit n G0 = 0) : ∀ t', ∑ i ∈ movesTo U B (G0, T0) adv t', mv U B (G0, T0) adv i + credit n (runS U B (G0, T0) adv t').val.1.1 ≤ #(movesTo U B (G0, T0) adv t') * (5 * lg n ^ 2)
  | 0 => by change 0 + credit n G0 ≤ _; rw [hc]; exact Nat.zero_le _
  | t'+1 => by
    have ih := mv_sum h0 hc t'
    have hh := runS_holds (U := U) (B := B) (T0 := T0) (adv := adv) h0 t'
    unfold movesTo at ih ⊢
    rw [range_add_one, filter_insert, (runS_next t').1]
    split_ifs with g
    · rw [(credit_set hh g).1]; exact ih
    · rw [sum_insert (by simp), card_insert_of_notMem (by simp), Nat.succ_mul]
      obtain ⟨-, -, -, -, h5, -⟩ := XGap.editG_cells hh (ed U B (G0, T0) adv t')
      rw [List.length_map] at h5
      change mv U B (G0, T0) adv t' + _ ≤ _ at h5
      omega

/-- **Insertions and deletions together.** -/
theorem move_cost {t X : ℕ} (hn : 1 ≤ n) (h0 : Holds n xs G0) (hc : credit n G0 = 0) (hx : ∀ v, some v ∈ xs → |v| ≤ U) (ha : IsAdvL U adv) (hX : ∀ j < t * slotN n, tm B T0 (advB U (advL G0 adv)) j ≤ X)
    {t' : ℕ} (ht : t' ≤ t) : ∑ i ∈ movesTo U B (G0, T0) adv t', ct U B (G0, T0) adv i ≤ #(movesTo U B (G0, T0) adv t') * ((5 * lg n ^ 2 + 1) * (X + 5) + (85 * lg n ^ 2 + 4 * lg n + 6)) := by
  have h1 := Nat.le_of_add_right_le (mv_sum (U := U) (B := B) (T0 := T0) (adv := adv) h0 hc t')
  calc ∑ i ∈ movesTo U B (G0, T0) adv t', ct U B (G0, T0) adv i
      ≤ ∑ i ∈ movesTo U B (G0, T0) adv t', ((X + 22) * mv U B (G0, T0) adv i + (X + 5 + 4 * lg n + 6)) := sum_le_sum fun i hi => by
        have := ct_le hn h0 hx ha hX ((mem_range.1 (mem_filter.1 hi).1).trans_le ht)
        refine this.trans (le_of_eq (by ring))
    _ = (X + 22) * ∑ i ∈ movesTo U B (G0, T0) adv t', mv U B (G0, T0) adv i + #(movesTo U B (G0, T0) adv t') * (X + 5 + 4 * lg n + 6) := by rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
    _ ≤ (X + 22) * (#(movesTo U B (G0, T0) adv t') * (5 * lg n ^ 2)) + #(movesTo U B (G0, T0) adv t') * (X + 5 + 4 * lg n + 6) := by gcongr
    _ = _ := by ring

end RangeLIS.PaperText.Cube.GapList
