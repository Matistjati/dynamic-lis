import RangeLIS.PaperText.SweepLine
import RangeLIS.PaperText.XGapText

/-!
# `lem:sweeps` in the words of the text

| text | here |
|---|---|
| "an array of `N = O(n Lg²)` positions, `N ≥ n`" | `sizeW n`, at most `768 lg² n (n+1)` |
| "every single insertion or deletion is `O(Lg⁴)` assignments" | `ms.length ≤ 910 lg⁴ n` |
| "at most one for each position" | `(ms.map Prod.fst).Nodup`, and so `ms.length ≤ sizeW n` |
| "to assign to a place or to empty it is one assignment" | **difference**: the whole page is written, at most `910 lg⁴ n` assignments |
| "`O(Lg⁵)` other time", "position in `O(Lg²)`", "built in `O(n Lg²)`" | **difference**: `lg⁶`, `lg³`, `n lg³` |

`XGap.Edit`, `XGap.listE` (the list after the operations `es`) are those of `lem_gaps`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Sweep
open Steps Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.XGap (Edit readM listE)

/-- The state after the operations `es`. -/
def layT (G : SwSt) (es : List Edit) : SwSt := es.foldl (fun G e => (editT G e).val.1) G

theorem layT_holds {n : ℕ} : ∀ (es : List Edit) {G : SwSt} {xs : List (Option ℤ)}, SHolds n xs G → SHolds n (listE n xs es) (layT G es)
  | [], _, _, h => h
  | e :: es, _, _, h => layT_holds es (editT_spec h e).1

/-- One position for each place, whatever the other end of the query is; it holds the content of the place. -/
theorem positions {n : ℕ} {ys : List (Option ℤ)} {G : SwSt} (h : SHolds n ys G) : ∃ p : ℕ → ℕ, (∀ l r, l ≤ r → r < ys.length → (rangeW G l r).val = some (p l, p r)) ∧
    (∀ l r, l < r → r < ys.length → p l < p r) ∧ ∀ l, l < ys.length → p l < sizeW n ∧ (cellsOf G)[p l]? = ys[l]? := by
  have hc := h.cnt
  have hl := h.len
  have Rl : (recs G.p.h G.t).length = ys.length + 1 := by rw [h.recs]; simp
  refine ⟨fun l => (pos G.p G.p.h G.t (l + 1) 0).val, fun l r h1 h2 => ?_, fun l r h1 h2 => ?_, fun l h1 => ?_⟩
  · simp only [rangeW, val_bind, if_pos (show l ≤ r ∧ l < G.len by omega), show min r (G.len - 1) = r by omega]; rfl
  · obtain ⟨u, a, u1, u2, u3, u4⟩ := pos_spec h.inv h.fits (q := l + 1) (by omega) 0
    obtain ⟨v, b, v1, v2, v3, v4⟩ := pos_spec h.inv h.fits (q := r + 1) (by omega) 0
    dsimp only
    rw [u1, v1, Nat.zero_add, Nat.zero_add]
    by_contra c
    have k : (cells G.p G.p.h G.t).take u = (cells G.p G.p.h G.t).take v ++ ((cells G.p G.p.h G.t).take u).drop v := by
      conv_lhs => rw [← List.take_append_drop v ((cells G.p G.p.h G.t).take u)]
      rw [List.take_take, min_eq_left (by omega)]
    have k2 := congrArg (fun l => (vals l).length) k
    simp only [vals_app, List.length_append, v2, u2, List.length_take, Rl] at k2
    omega
  · obtain ⟨u, a, u1, u2, u3, u4⟩ := pos_spec h.inv h.fits (q := l + 1) (by omega) 0
    dsimp only
    rw [u1, Nat.zero_add]
    have ul := (List.getElem?_eq_some_iff.1 u3).1
    refine ⟨by rw [← h.length_cells, cellsOf, List.length_map]; exact ul, ?_⟩
    rw [h.recs, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem h1] at u4
    rw [cellsOf, List.getElem?_map, u3, List.getElem?_eq_getElem h1, ← Option.some.inj u4]
    simp [XGap.cell, XGap.decode_code]

/-- **lem:sweeps** (paper 1). "Let `n ≥ 1`. A list that never has more than `n` places can be kept in its order in an array of `N = O(n Lg²)` positions, `N ≥ n`, some of them empty, such that *every single* insertion or deletion is `O(Lg⁴)` assignments , at most one for each position [...].
The position of a place with a given number is found in [polylogarithmic] time, and the array is built in [`O(n polylog)`] time."

`cellsOf G` is the array for the state `G`; `es` are the operations so far, in any order; all numbers count from 0.
`pos l` is the one position of the place `l`: it grows with `l` and holds the content of the place, also if this is empty; `rangeW G l r` finds the positions of `l` and `r`. The whole array holds the values of the list and nothing else; the bounds hold for every operation `e`, also one that assigns to a place, empties it, or does nothing. -/
theorem lem_sweeps {n : ℕ} {xs : List (Option ℤ)} (hx : xs.length ≤ n) : let G₀ := (startW n xs).val
    (n + 1 ≤ sizeW n ∧ sizeW n ≤ 768 * lg n ^ 2 * (n + 1)) ∧ ((arrW G₀).val = cellsOf G₀ ∧ (startW n xs).cost + (arrW G₀).cost ≤ 9980 * lg n ^ 3 * (n + 1)) ∧
    ∀ es : List Edit, let G := layT G₀ es; let ys := listE n xs es
      (cellsOf G).length = sizeW n ∧ vals (cellsOf G) = vals ys ∧
      (∃ pos : ℕ → ℕ, (∀ l r, l ≤ r → r < ys.length → (rangeW G l r).val = some (pos l, pos r)) ∧ (∀ l r, l < r → r < ys.length → pos l < pos r) ∧
        ∀ l, l < ys.length → pos l < sizeW n ∧ (cellsOf G)[pos l]? = ys[l]?) ∧
      (∀ l r, (rangeW G l r).cost ≤ 2701 * lg n ^ 3) ∧
      ∀ e : Edit, let R := editT G e; let ms := R.val.2.map readM
        opsApply (cellsOf G) ms = cellsOf (layT G₀ (es ++ [e])) ∧ (∀ m ∈ ms, m.1 < sizeW n) ∧ (ms.map Prod.fst).Nodup ∧ ms.length ≤ 910 * lg n ^ 4 ∧ ms.length ≤ sizeW n ∧ R.cost ≤ 750000 * lg n ^ 6 := by
  intro G₀
  obtain ⟨g1, g2⟩ := startW_spec hx
  have c1 := startW_cost hx
  have c2 := arrW_cost g1
  have N := sizeW_le n
  have l1 : lg n ^ 2 ≤ lg n ^ 3 := Nat.pow_le_pow_right (by have := two_le_lg n; omega) (by norm_num)
  refine ⟨⟨le_sizeW n, N⟩, ⟨g2, ?_⟩, fun es => ?_⟩
  · have := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_left 7680 l1)
    linarith
  · intro G ys
    have h : SHolds n ys G := layT_holds es g1
    refine ⟨h.length_cells, h.vals_cells, positions h, rangeW_cost h, fun e => ?_⟩
    · obtain ⟨-, a2, a3, a4⟩ := editT_spec h e
      obtain ⟨a5, a6⟩ := editT_cost h e
      have e1 : layT G₀ (es ++ [e]) = (editT G e).val.1 := by rw [layT, List.foldl_append]; rfl
      refine ⟨by rw [e1]; exact a2, fun m hm => ?_, by rw [List.map_map]; exact editT_nodup h e, by rw [List.length_map]; exact a6, by rw [List.length_map]; exact a4, a5⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
      exact a3 k hk

end RangeLIS.PaperText.Sweep
