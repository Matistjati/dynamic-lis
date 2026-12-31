import RangeLIS.PaperText.XGapSingle
import RangeLIS.PaperText.XGapTradeSize

/-!
# Section 20 of paper 1 of both papers: the lemmas in the words of the text

* **`lem_two_cells`**: paper 2, lem:two-cells.
* **`lem_gaps`**: paper 1, lem:gaps.

The corollaries: `list_trade`, `list_powers` (`XGapTradeMain.lean`, paper 2, cor:indel-below), `cor_indel` (`XGapLine.lean`, paper 1, cor:indel (a)).
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.B (cells cells_length rangeLis_cells)

/-! ### lem:two-cells -/

theorem twice_append (b : ℤ) (c : Option ℤ) : ∀ a : Arr, twice b (a ++ [c]) = twice b a ++ [b, low b c]
  | [] => rfl
  | d :: a => by rw [List.cons_append, twice, twice, twice_append b c a]; rfl

theorem cells_twice {b : ℤ} {A : ℕ → Option ℤ} {A' : ℕ → ℤ} : ∀ n : ℕ, (∀ h, 1 ≤ h → h ≤ n → A' (2 * h - 1) = b ∧ A' (2 * h) = (A h).getD b) → cells (2 * n) (fun h => some (A' h)) = (twice b (cells n A)).map some
  | 0, _ => rfl
  | n + 1, h => by
    have ih := cells_twice n fun k h1 h2 => h k h1 (by omega)
    obtain ⟨h1, h2⟩ := h (n + 1) (by omega) le_rfl
    have e1 : cells (2 * (n + 1)) (fun h => some (A' h)) = cells (2 * n) (fun h => some (A' h)) ++ [some (A' (2 * (n + 1) - 1)), some (A' (2 * (n + 1)))] := by
      rw [cells, cells, show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ, List.map_append, List.map_append, List.append_assoc]; rfl
    have e2 : cells (n + 1) A = cells n A ++ [A (n + 1)] := by rw [cells, cells, List.range_succ, List.map_append]; rfl
    rw [e1, e2, ih, twice_append, List.map_append, h1, h2]; rfl

/-- **lem:two-cells** (paper 2). "Let `A[1..n]` be an array in which positions may be empty.  Let `A'[1..2n]` have, for `1 ≤ h ≤ n`, `A'[2h-1] = ⊥` and `A'[2h] = A[h]`, or `A'[2h] = ⊥` if position `h` of `A` is empty.  Then `LIS(A'[2l-1..2r]) = LIS(A[l..r]) + 1` for `1 ≤ l ≤ r ≤ n`.
This is also true if all positions of `A[l..r]` are empty."  "`⊥` is a number below all values that occur": here a given integer `b`.  Difference: `⊥` as an extra symbol, which the text also allows, is not in Lean. -/
theorem lem_two_cells {n : ℕ} {b : ℤ} {A : ℕ → Option ℤ} {A' : ℕ → ℤ} (below : ∀ h, 1 ≤ h → h ≤ n → ∀ v, A h = some v → b < v) (def' : ∀ h, 1 ≤ h → h ≤ n → A' (2 * h - 1) = b ∧ A' (2 * h) = (A h).getD b) :
    ∀ l r, 1 ≤ l → l ≤ r → r ≤ n → LISr (fun h => some (A' h)) (2 * l - 1) (2 * r) = LISr A l r + 1 := by
  intro l r hl hlr hr
  have small : ∀ v, some v ∈ cells n A → b < v := fun v hv => by
    obtain ⟨i, hi, e⟩ := List.mem_map.1 hv
    exact below (i + 1) (by omega) (by have := List.mem_range.1 hi; omega) v e
  rw [← rangeLis_cells (n := 2 * n) _ (by omega) (by omega) (by omega), ← rangeLis_cells (n := n) A hl hlr hr, cells_twice n def', ← lis_twice small (by omega) (by rw [cells_length]; omega)]
  congr 1 <;> omega

/-! ### lem:gaps -/

/-- The list, and its layout, after the operations `es`. -/
def listE (n : ℕ) (xs : Arr) (es : List Edit) : Arr := es.foldl (Edit.after n) xs
def layE (G : GapSt) (es : List Edit) : GapSt := es.foldl (fun G e => (editG G e).val.1) G

/-- The number of assignments for the insertions and deletions among `es`. -/
def written : GapSt → List Edit → ℕ
  | _, [] => 0
  | G, e :: es => (if e.moves then (editG G e).val.2.length else 0) + written (editG G e).val.1 es

theorem written_le {n : ℕ} : ∀ (es : List Edit) {G : GapSt} {xs : Arr}, Holds n xs G → Holds n (listE n xs es) (layE G es) ∧ written G es + credit n (layE G es) ≤ credit n G + (es.filter Edit.moves).length * (5 * lg n ^ 2)
  | [], G, xs, h => ⟨h, by simp [written, layE]⟩
  | e :: es, G, xs, h => by
    obtain ⟨a1, -, -, -, a5, -⟩ := editG_cells h e
    rw [List.length_map] at a5
    obtain ⟨h1, h2⟩ := written_le es a1
    refine ⟨h1, ?_⟩
    have e1 : layE G (e :: es) = layE (editG G e).val.1 es := rfl
    rw [e1, written, List.filter_cons]
    cases k : e.moves with
    | true => simp only [ite_true, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    | false =>
      cases e with
      | ins i c => cases k
      | del i => cases k
      | set i c =>
        rw [set_credit h] at h2
        simpa using h2

/-- One position for each place, whatever the other end of the query is; and it holds the content of the place. -/
theorem places {n : ℕ} (hn : 1 ≤ n) {xs : Arr} (hx : xs.length ≤ n) (es : List Edit) :
    let G := layE (startG n xs).val es; let ys := listE n xs es
    ∃ pos : ℕ → ℕ, (∀ l r, l ≤ r → r < ys.length → (gapRange G l r).val = some (pos l, pos r)) ∧ (∀ l r, l < r → r < ys.length → pos l < pos r) ∧
      ∀ l, l < ys.length → (cellsOf G)[pos l]? = ys[l]? := by
  intro G ys
  have h : Holds n ys G := (written_le es (startG_spec hn hx).1).1
  have hc : G.lay.cnt = ys.length := by have := GInv.cnt h; rwa [List.length_map] at this
  have key : ∀ l r, l ≤ r → r < ys.length → (gapRange G l r).val = some ((findLay G.s G.w 0 l G.lay).val, (findLay G.s G.w 0 r G.lay).val) := by
    intro l r h1 h2
    have e : min r (G.lay.cnt - 1) = r := by omega
    simp only [gapRange, val_bind, val_pure, val_ite, e]
    rw [ite_eq_left ⟨h1, by omega⟩]
  refine ⟨fun l => (findLay G.s G.w 0 l G.lay).val, key, fun l r h1 h2 => ?_, fun l h1 => ?_⟩
  · obtain ⟨a, -⟩ := gapRange_elems h l r
    rcases a with ⟨a, -⟩ | ⟨p, q, a1, -, -, -, -, a6⟩
    · rw [key l r h1.le h2] at a; cases a
    · rw [key l r h1.le h2] at a1
      cases a1
      exact a6 h1 (by rw [List.length_map]; exact h2)
  · obtain ⟨a, -⟩ := gapRange_elems h l l
    rcases a with ⟨a, -⟩ | ⟨p, q, a1, -, a3, a4, a5, -⟩
    · rw [key l l le_rfl h1] at a; cases a
    · rw [key l l le_rfl h1] at a1
      cases a1
      set p := (findLay G.s G.w 0 l G.lay).val
      have s1 : seg (slots (slotS n) G.lay) p (p + 1) = [(slots (slotS n) G.lay)[p]] := by
        rw [seg, List.take_add_one, List.drop_append, List.drop_eq_nil_of_le (by simp)]
        simp [List.getElem?_eq_getElem a3, Nat.min_eq_left a3.le]
      have s2 : ((ys.map code).take (l + 1)).drop l = [code ys[l]] := by
        rw [List.take_add_one, List.drop_append, List.drop_eq_nil_of_le (by simp)]
        simp [List.getElem?_eq_getElem h1, Nat.min_eq_left h1.le]
      rw [s1, s2] at a4
      have : (slots (slotS n) G.lay)[p] = some (code ys[l]) := by
        cases k : (slots (slotS n) G.lay)[p] with
        | none => rw [k] at a4; simp [vals] at a4
        | some v => rw [k] at a4; simp [vals] at a4; rw [a4]
      show (cellsOf G)[(findLay G.s G.w 0 l G.lay).val]? = ys[l]?
      have hp : (findLay G.s G.w 0 l G.lay).val = p := rfl
      rw [hp]; clear_value p
      rw [cellsOf, h.s_eq, List.getElem?_map, List.getElem?_eq_getElem a3, this, List.getElem?_eq_getElem h1]
      simp [cell, decode_code]

/-- **lem:gaps** (paper 1). "Let `n ≥ 1`.  A list that never has more than `n` places can be kept in its order in an array of `N` positions, `n ≤ N ≤ 12n`, some of them empty.  The array is built in `O(n)` time.  To assign to a place or to empty it is one assignment to one position.  For every `k` the first `k`
insertions and deletions together are `O(k Lg²)` assignments.  The position of a place with a given number is found in `O(Lg)` time.  All other work takes `O(Lg)` time for each operation and `O(1)` for each assignment."

Here `N = slotN n`, `cellsOf G` is the array for the layout `G`, `es` are the operations so far, in any order, and all numbers count from 0.
*Order*: the positions `p ≤ q` that are found for the places `l ≤ r` hold these two places, `p < q` for `l < r`, and the positions from `p` to `q` hold the values of the places from `l` to `r`, in order.
`pos l` is the one position of the place `l`: it does not depend on the other end of the query, grows with `l`, and holds the content of the place, also if this is empty.  The whole array holds the values of the list and nothing else: all other cells are empty.
Differences: a place that is assigned with its old content also counts as one assignment, and an operation at a place that does not exist as none (so "at most one"); `Lg` is `lg n = ⌊log₂(n + 2)⌋ + 1`. -/
theorem lem_gaps {n : ℕ} (hn : 1 ≤ n) {xs : Arr} (hx : xs.length ≤ n) : let G₀ := (startG n xs).val
    (n ≤ slotN n ∧ slotN n ≤ 12 * n) ∧ ((cellsG G₀).val = cellsOf G₀ ∧ (startG n xs).cost + (cellsG G₀).cost ≤ 130 * n) ∧
    ∀ es : List Edit, let G := layE G₀ es; let ys := listE n xs es
      (cellsOf G).length = slotN n ∧
      (∀ l r, l ≤ r → r < ys.length → ∃ p q, (gapRange G l r).val = some (p, q) ∧ p ≤ q ∧ q < slotN n ∧ (l = r → p = q) ∧ (l < r → p < q) ∧ vals (seg (cellsOf G) p (q + 1)) = vals (seg ys l (r + 1)) ∧ (gapRange G l r).cost ≤ 2 * lg n + 3) ∧
      vals (cellsOf G) = vals ys ∧
      (∃ pos : ℕ → ℕ, (∀ l r, l ≤ r → r < ys.length → (gapRange G l r).val = some (pos l, pos r)) ∧ (∀ l r, l < r → r < ys.length → pos l < pos r) ∧ ∀ l, l < ys.length → (cellsOf G)[pos l]? = ys[l]?) ∧
      (∀ e : Edit, let R := editG G e; let ms := R.val.2.map readM
        opsApply (cellsOf G) ms = cellsOf (layE G₀ (es ++ [e])) ∧ (∀ m ∈ ms, m.1 < slotN n) ∧ (e.moves = false → ms.length ≤ 1) ∧ R.cost ≤ 16 * ms.length + 4 * lg n + 4) ∧
      written G₀ es ≤ (es.filter Edit.moves).length * (5 * lg n ^ 2) := by
  intro G₀
  obtain ⟨g1, g2, g3, g4⟩ := startG_spec hn hx
  refine ⟨⟨by have := slotN_ge n; omega, slotN_le' hn⟩, ⟨g2, g4⟩, fun es => ?_⟩
  intro G ys
  obtain ⟨h, w⟩ := written_le es g1
  rw [g3, Nat.zero_add] at w
  refine ⟨h.length_cells, fun l r hl hr => ?_, h.vals_cells, places hn hx es, fun e => ?_, (Nat.le_add_right _ _).trans w⟩
  · obtain ⟨a, b⟩ := gapRange_elems h l r
    have len : (ys.map code).length = ys.length := List.length_map _
    rcases a with ⟨-, a⟩ | ⟨p, q, a1, a2, a3, a4, a5, a6⟩
    · exact absurd ⟨hl, by rw [len]; omega⟩ a
    · refine ⟨p, q, a1, a2, by rwa [slotLen h] at a3, a5, fun c => a6 c (by rw [len]; exact hr), ?_, b.trans (by have := slotH_le n; omega)⟩
      rw [cellsOf, h.s_eq, seg, ← List.map_take, ← List.map_drop]
      rw [seg] at a4
      rw [vals_cell, a4, ← List.map_take, ← List.map_drop, decode_codes, seg]
  · obtain ⟨-, a2, a3, -, -, a6⟩ := editG_cells h e
    have e1 : layE G₀ (es ++ [e]) = (editG G e).val.1 := by rw [layE, List.foldl_append]; rfl
    refine ⟨by rw [e1]; exact a2, fun m hm => (a3 m hm).1, fun k => ?_, a6⟩
    cases e with
    | ins i c => cases k
    | del i => cases k
    | set i c => rw [List.length_map]; exact setG_one G i c

end RangeLIS.PaperText.XGap
