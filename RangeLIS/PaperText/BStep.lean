import RangeLIS.PaperText.BPaths
import RangeLIS.PaperText.BConv

set_option linter.style.longLine false

/-!
# Section "Computing canonical paths": lem:step (Section 15 of paper 1)

`MidAsk` is a middle ask of a round, given by its start `x` and its segments `R_t = [lo t, hi t]`. What lem:neighbour says of the segments is `MidAsk.OK`
(`mid_of_neighbour`). Children are counted from 0, so "the child `t+1`" of the text is number `t`.
-/

namespace RangeLIS.PaperText.B

open RangeLIS.Corridor RangeLIS.Corridor.Alg

/-- A middle ask: its start and its segments. -/
structure MidAsk where
  x : ℕ
  lo : ℕ → ℕ
  hi : ℕ → ℕ

/-- What lem:neighbour gives: `R_0 = {x}`, `R_{t} × R_{t+1}` is a box, everything is `≤ n`, and part (b). -/
structure MidAsk.OK (n : ℕ) (v : Alg.View) (rev : Bool) (m : MidAsk) : Prop where
  first : m.lo 0 = m.x ∧ m.hi 0 = m.x
  ne : ∀ t ≤ v.k, m.lo t ≤ m.hi t
  mono : ∀ t < v.k, m.lo t ≤ m.lo (t + 1) ∧ m.hi t ≤ m.hi (t + 1)
  top : ∀ t ≤ v.k, m.hi t ≤ n
  pred : ∀ t, 1 ≤ t → t < v.k → ∀ z, m.lo (t + 1) ≤ z → z ≤ m.hi (t + 1) → ∀ s,
    GreatestBest (Set.Icc m.x z) (fun s => v.P n rev t m.x s + v.A n rev t s z) s → m.lo t ≤ s ∧ s ≤ m.hi t

/-- `γ_t(s) = P_t(x,s) - P⁰_t(x,s)`. -/
def MidAsk.gam (n : ℕ) (v : Alg.View) (rev : Bool) (m : MidAsk) (t s : ℕ) : ℤ := v.P n rev t m.x s - v.P₀ n rev t m.x s

/-- Two middle asks in this order: between them there is an ask whose path `p*` is known; so "`max R^i_t ≤ p*_t ≤ min R^{i+1}_t`". -/
def MidAsk.Before (v : Alg.View) (m m' : MidAsk) : Prop := m.x ≤ m'.x ∧ ∀ t ≤ v.k, m.hi t ≤ m'.lo t

theorem MidAsk.OK.low {n : ℕ} {v : Alg.View} {rev : Bool} {m : MidAsk} (h : m.OK n v rev) : ∀ t ≤ v.k, m.x ≤ m.lo t
  | 0, _ => h.first.1.ge
  | t + 1, ht => (h.low t (by omega)).trans (h.mono t ht).1

/-! ### Changes along a list of pairs -/

theorem chg_reverse (l : List ℤ) : W3.chg l.reverse = W3.chg l := by
  rw [W3.chg_eq, W3.chg_eq, List.length_reverse, ← W3.breaks_refl (fun i => l.getD i 0)]
  rcases Nat.eq_zero_or_pos l.length with h0 | h0
  · rw [List.length_eq_zero_iff.1 h0]; rfl
  · exact V9.breaks_congr fun i _ hi => congrFun (List.getD_reverse (l := l) i (by omega)) 0

theorem breaks_eq_chg (f : ℕ → ℤ) {a b : ℕ} (h : a ≤ b) : breaks f a b = W3.chg ((List.range' a (b + 1 - a)).map f) := by
  have e : ((List.range' a (b + 1 - a)).map f).length - 1 = b - a := by simp; omega
  rw [W3.chg_eq, e, W3.breaks_sum, breaks, Finset.card_filter, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have h3 : ∀ i < b + 1 - a, ((List.range' a (b + 1 - a)).map f).getD i 0 = f (a + i) := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
  rw [h3 i (by omega), h3 (i + 1) (by omega), ← Nat.add_assoc]

/-- "Consider the pairs `(x^i, s)` with `s ∈ R^i_t`, for `i = 1, …, N'` and increasing `s`. Both coordinates never decrease along this list. By lem:count (a) …
`P_t - P⁰_t` changes at most `2d` times along the list. So the `N'` functions have at most `2d` breaks together." -/
theorem sum_breaks {e : ℕ} {w w' : Word} (E : Edits e w w') (l : List (ℕ × ℕ × ℕ)) (h1 : ∀ p ∈ l, p.2.1 ≤ p.2.2)
    (h2 : l.Pairwise fun p p' => p.1 ≤ p'.1 ∧ p.2.2 ≤ p'.2.1) :
    (l.map fun p => breaks (fun s => T w' p.1 s - T w p.1 s) p.2.1 p.2.2).sum ≤ 2 * e := by
  let row : ℕ × ℕ × ℕ → List (ℕ × ℕ) := fun p => (List.range' p.2.1 (p.2.2 + 1 - p.2.1)).map fun s => (p.1, s)
  let f : ℕ × ℕ → ℤ := fun p => T w' p.1 p.2 - T w p.1 p.2
  have h3 : (l.map fun p => breaks (fun s => T w' p.1 s - T w p.1 s) p.2.1 p.2.2).sum ≤ W3.chg ((l.flatMap row).map f) := by
    clear h2
    induction l with
    | nil => simp [W3.chg]
    | cons p l ih =>
      have := ih fun q hq => h1 q (by simp [hq])
      have h4 := breaks_eq_chg (fun s => T w' p.1 s - T w p.1 s) (h1 p (by simp))
      have h5 := W3.chg_append ((row p).map f) ((l.flatMap row).map f)
      have h6 : (row p).map f = (List.range' p.2.1 (p.2.2 + 1 - p.2.1)).map fun s => T w' p.1 s - T w p.1 s := by simp [row, f, Function.comp_def]
      rw [h6] at h5
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, h4]
      rw [h6]; omega
  refine h3.trans ?_
  rw [← chg_reverse, ← List.map_reverse]
  refine W3.chg_edits E (List.pairwise_reverse.2 ?_)
  refine List.pairwise_flatMap.2 ⟨fun p _ => ?_, h2.imp fun {p p'} hp a ha a' ha' => ?_⟩
  · refine List.pairwise_map.2 ((List.pairwise_lt_range' (step := 1)).imp fun h => ⟨le_rfl, h.le⟩)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 ha'
    rw [List.mem_range'_1] at hs hs'
    exact ⟨hp.1, by have := hp.2; simp only; omega⟩

/-- Breaks of a function in backward coordinates. -/
theorem breaks_flip (f : ℕ → ℤ) {n lo hi : ℕ} (hn : hi ≤ n) : breaks (fun y => f (n - y)) (n - hi) (n - lo) = breaks f lo hi := by
  unfold breaks
  refine Finset.card_nbij' (fun i => n - 1 - i) (fun i => n - 1 - i) ?_ ?_ ?_ ?_ <;> intro i hi' <;>
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hi' ⊢
  · obtain ⟨h1, h2⟩ := hi'
    refine ⟨by omega, ?_⟩
    rw [show n - 1 - i + 1 = n - i by omega, show n - 1 - i = n - (i + 1) by omega]
    exact h2.symm
  · obtain ⟨h1, h2⟩ := hi'
    refine ⟨by omega, ?_⟩
    rw [show n - (n - 1 - i) = i + 1 by omega, show n - (n - 1 - i + 1) = i by omega]
    exact h2.symm
  · omega
  · omega

end RangeLIS.PaperText.B
