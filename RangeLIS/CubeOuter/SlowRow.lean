module

public import RangeLIS.CubeOuter.SlowDefs
public import RangeLIS.CubeOuter.ChainTails

/-!
# The cells of a block as a tree: values and steps

Proofs about `rowS`, `putS`, `listS` of `SlowDefs.lean`. `Row.Is d t lo f`: the tree `t` of height `d` holds the cells `f lo, …, f (lo + 2 ^ d - 1)`.
`row_points`: the points read from the tree of block `k` are those of the array in the strip of this block.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Slow

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open O7 (bd strip sorted_ext)

def Row.Is : ℕ → Row → ℕ → (ℕ → Option ℤ) → Prop
  | 0, .cell o, lo, f => o = f lo
  | d + 1, .pair h l r, lo, f => h = 2 ^ d ∧ Row.Is d l lo f ∧ Row.Is d r (lo + 2 ^ d) f
  | 0, .pair _ _ _, _, _ => False
  | _ + 1, .cell _, _, _ => False

/-- The cells of an array; those from `hi` on are taken as empty. -/
def cellsOf (a : Arr) (hi i : ℕ) : Option ℤ := if i < hi then a.toArray.getD i none else none

theorem Row.Is.congr {f f' : ℕ → Option ℤ} : ∀ {d : ℕ} {t : Row} {lo : ℕ}, Row.Is d t lo f → (∀ i, lo ≤ i → i < lo + 2 ^ d → f i = f' i) →
    Row.Is d t lo f'
  | 0, .cell o, lo, h, e => by have := e lo le_rfl (by simp); exact Eq.trans h this
  | d + 1, .pair _ l r, lo, h, e => by
    have p : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    exact ⟨h.1, h.2.1.congr fun i h1 h2 => e i h1 (by omega), h.2.2.congr fun i h1 h2 => e i (by omega) (by omega)⟩
  | 0, .pair _ _ _, _, h, _ => h.elim
  | _ + 1, .cell _, _, h, _ => h.elim

theorem rowS_ok (a : Arr) (hi : ℕ) : ∀ d lo : ℕ, Row.Is d (rowS a.toArray hi d (2 ^ d) lo).val lo (cellsOf a hi) ∧
    (rowS a.toArray hi d (2 ^ d) lo).cost + 1 = 2 ^ (d + 1)
  | 0, lo => ⟨rfl, rfl⟩
  | d + 1, lo => by
    obtain ⟨h1, h2⟩ := rowS_ok a hi d lo
    obtain ⟨h3, h4⟩ := rowS_ok a hi d (lo + 2 ^ d)
    have p : 2 ^ (d + 1) / 2 = 2 ^ d := by rw [pow_succ]; omega
    simp only [rowS, val_bind, cost_bind, cost_tick, val_pure, cost_pure, p]
    refine ⟨⟨rfl, h1, h3⟩, ?_⟩
    rw [pow_succ 2 (d + 1)]
    omega

theorem putS_ok (o : Option ℤ) {f : ℕ → Option ℤ} : ∀ (d : ℕ) (t : Row) (lo i : ℕ), Row.Is d t lo f → i < 2 ^ d →
    Row.Is d (putS o t i).val lo (Function.update f (lo + i) o) ∧ (putS o t i).cost = d + 1
  | 0, .cell _, lo, i, _, hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨by simp [putS, Row.Is], rfl⟩
  | d + 1, .pair _ l r, lo, i, ⟨e, h⟩, hi => by
    subst e
    have p : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases q : i < 2 ^ d
    · obtain ⟨h1, h2⟩ := putS_ok o d l lo i h.1 q
      simp only [putS, q, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
      exact ⟨⟨rfl, h1, h.2.congr fun j h3 _ => (Function.update_of_ne (by omega) _ _).symm⟩, by omega⟩
    · obtain ⟨h1, h2⟩ := putS_ok o d r (lo + 2 ^ d) (i - 2 ^ d) h.2 (by omega)
      simp only [putS, q, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
      rw [show lo + 2 ^ d + (i - 2 ^ d) = lo + i by omega] at h1
      exact ⟨⟨rfl, h.1.congr fun j _ h4 => (Function.update_of_ne (by omega) _ _).symm, h1⟩, by omega⟩
  | 0, .pair _ _ _, _, _, h, _ => h.elim
  | _ + 1, .cell _, _, _, h, _ => h.elim

/-- The points among the `len` cells from `lo` on. -/
def ptsOf (f : ℕ → Option ℤ) (lo len : ℕ) : List Point := (List.range' lo len).filterMap fun i => (f i).map fun v => ((i : ℤ), v)

theorem listS_ok {f : ℕ → Option ℤ} : ∀ (d : ℕ) (t : Row) (lo : ℕ) (acc : List Point), Row.Is d t lo f →
    (listS t lo acc).val = ptsOf f lo (2 ^ d) ++ acc ∧ (listS t lo acc).cost + 1 = 2 ^ (d + 1)
  | 0, .cell o, lo, acc, h => by
    have h : o = f lo := h
    subst h
    cases e : f lo <;> simp [listS, ptsOf, e]
  | d + 1, .pair _ l r, lo, acc, ⟨e, h⟩ => by
    subst e
    obtain ⟨h1, h2⟩ := listS_ok d r (lo + 2 ^ d) acc h.2
    obtain ⟨h3, h4⟩ := listS_ok d l lo (listS r (lo + 2 ^ d) acc).val h.1
    have p : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    simp only [listS, val_bind, cost_bind, cost_tick]
    refine ⟨?_, by rw [pow_succ 2 (d + 1)]; omega⟩
    rw [h3, h1, ← List.append_assoc, p]
    unfold ptsOf
    rw [← List.filterMap_append]
    congr 2
    simp
  | 0, .pair _ _ _, _, _, h => h.elim
  | _ + 1, .cell _, _, _, h => h.elim

theorem ptsOf_mem (f : ℕ → Option ℤ) (lo len : ℕ) (z : Point) : z ∈ ptsOf f lo len ↔ ∃ i : ℕ, lo ≤ i ∧ i < lo + len ∧ f i = some z.2 ∧ z.1 = i := by
  unfold ptsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, h1, h2⟩
    obtain ⟨v, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    rw [List.mem_range'_1] at h1
    exact ⟨i, h1.1, h1.2, h3, rfl⟩
  · rintro ⟨i, h1, h2, h3, h4⟩
    exact ⟨i, List.mem_range'_1.2 ⟨h1, h2⟩, by rw [h3]; exact congrArg some (Prod.ext h4.symm rfl)⟩

theorem ptsOf_sorted (f : ℕ → Option ℤ) (lo len : ℕ) : Sorted (ptsOf f lo len) := by
  refine List.Pairwise.filterMap _ (R := (· < ·)) ?_ (List.pairwise_lt_range' (s := lo) (n := len))
  intro i j hij z hz w hw
  obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hz
  obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 hw
  change (i : ℤ) < (j : ℤ)
  exact_mod_cast hij

/-- **The points of block `k`.** -/
theorem row_points {a : Arr} {M k d : ℕ} (hd : M ≤ 2 ^ d) {t : Row} (h : Row.Is d t (k * M) (cellsOf a ((k + 1) * M))) :
    (listS t (k * M) []).val = strip a (bd a.length M k) (bd a.length M (k + 1)) := by
  rw [(listS_ok d t (k * M) [] h).1, List.append_nil, ← (O7.pointsS_ok a M k).1]
  obtain ⟨h1, -, h3⟩ := O7.pointsS_mem a.toArray M (k * M)
  refine sorted_ext (ptsOf_sorted _ _ _) h1 fun z => ?_
  rw [ptsOf_mem, h3]
  refine exists_congr fun i => and_congr_right fun h4 => ?_
  have e : (k + 1) * M = k * M + M := by ring
  constructor
  · rintro ⟨-, h6, h7⟩
    unfold cellsOf at h6
    split_ifs at h6 with q
    exact ⟨by omega, h6, h7⟩
  · rintro ⟨h5, h6, h7⟩
    exact ⟨by omega, by unfold cellsOf; rw [ite_eq_left (by omega)]; exact h6, h7⟩

/-- One cell of the array changed. -/
theorem cellsOf_set {a : Arr} {x hi : ℕ} (hx : x < a.length) (hh : x < hi) (o : Option ℤ) :
    cellsOf (a.set x o) hi = Function.update (cellsOf a hi) x o := by
  funext i
  unfold cellsOf
  by_cases e : i = x
  · subst e
    rw [Function.update_self, ite_eq_left hh, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_set_self hx]; rfl
  · rw [Function.update_of_ne e, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_toArray,
      List.getElem?_set_ne (Ne.symm e)]

end DynLIS.CubeOuter.Slow
