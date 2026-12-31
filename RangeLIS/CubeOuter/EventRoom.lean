module

public import RangeLIS.CubeOuter.EventProg
public import RangeLIS.CubeOuter.EventList
public import RangeLIS.CubeOuter.LocalBasic

/-!
# One window through an event, values and steps

`Good`: the clause of `Rooms` for one window. Proved from `LongGood` and `ShortPartGood`:

* `good_far`: a window that does not hold the value of the point is right for the new points without any work.
* `admit_spec`: after `admitS` the new value has a row.
* `change_spec`: `changeS` gives the window before and after, and a report that is right (`Told`).

The steps are bounded with a number `N` that bounds `T + (pivots + 1) (1 + 2^k)` for the layers of the window.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O6

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps

variable {β π τ : Type} {M R : ℕ}

section
variable (long : π → Sit → Prop) (short : τ → Sit → Prop) (T c : ℕ) (l r : ℤ) (ω : Tape (Shared.Scale M) R)

/-- What `Rooms` says about one window. -/
def Good (Y : Grid) (V : Finset ℤ) (D : ℤ → ℤ) (X : Grid) (age : ℕ) (ρ : Room π τ) : Prop :=
  (ρ.win.k = 0 → ∃ s ∈ ρ.short, ∃ a ≤ age, short s ⟨ρ.win, V.filter fun v => ρ.win.Holds v, D, X, [], a⟩) ∧ ρ.layers.length = R ∧
    ∀ (q : Fin R) s, ρ.layers[q.val]? = some s → ∃ ps, Listed ρ.win Y l r T c ω q ps ∧
      ∃ a ≤ age, long s ⟨ρ.win, V.filter fun v => ρ.win.Holds v, D, X, ps, a⟩

/-- A right report: `lo` and `hi` are the points without and with the new one; `B` bounds the number of bands. -/
def Told (Y lo hi : Grid) (B : ℕ) (ρ : Report) : Prop :=
  (ρ.win.k = 0 → IsBands ρ.win lo hi l r ρ.bands ∧ ρ.bands.length ≤ B) ∧ ρ.gains.length = R ∧
    ∀ q : Fin R, ∃ gs ps, ρ.gains[q.val]? = some gs ∧ Listed ρ.win Y l r T c ω q ps ∧ gs.size = ps.length ∧
      ∀ (t : ℕ) p o, ps[t]? = some p → gs[t]? = some o → ∀ j ≥ p.2, ρ.win.Covers p.2 j →
        score hi p (r, j) = score lo p (r, j) + bump o j

end

variable {long : π → Sit → Prop} {short : τ → Sit → Prop} {T c : ℕ} {l r : ℤ} {ω : Tape (Shared.Scale M) R}
  {Y X X' lo hi : Grid} {V : Finset ℤ} {D : ℤ → ℤ} {age n κ N : ℕ} {ρ : Room π τ} {K : Kit β π τ M R} {P₃ P₄ : Price} {y : ℤ} {z : Point}

theorem Good.mono (h : Good long short T c l r ω Y V D X age ρ) {age' : ℕ} (le : age ≤ age') : Good long short T c l r ω Y V D X age' ρ :=
  ⟨fun k => let ⟨s, a, b, d, e⟩ := h.1 k; ⟨s, a, b, d.trans le, e⟩, h.2.1,
    fun q s hs => let ⟨ps, a, b, d, e⟩ := h.2.2 q s hs; ⟨ps, a, b, d.trans le, e⟩⟩

theorem mem_layer (h : ρ.layers.length = R) {x : π} (hx : x ∈ ρ.layers) : ∃ q : Fin R, ρ.layers[q.val]? = some x := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hx
  exact ⟨⟨i, h ▸ hi⟩, by rw [List.getElem?_eq_getElem hi, e]⟩

theorem filter_insert {w : Win} (h : w.Holds y) (V : Finset ℤ) :
    (insert y V).filter (fun v => w.Holds v) = insert y (V.filter fun v => w.Holds v) := by
  rw [Finset.filter_insert, ite_eq_left h]

theorem filter_far {w : Win} (h : ¬ w.Holds y) (V : Finset ℤ) :
    (insert y V).filter (fun v => w.Holds v) = V.filter fun v => w.Holds v := by
  rw [Finset.filter_insert, ite_eq_right h]

/-- A window that does not hold the value needs no row for it. -/
theorem good_wide (h : Good long short T c l r ω Y V D X age ρ) (far : ¬ ρ.win.Holds y) :
    Good long short T c l r ω Y (insert y V) D X age ρ := by
  unfold Good
  rw [filter_far far]
  exact h

/-- The points of a window that does not hold the point stay. -/
theorem pts_far {w : Win} (h : ¬ w.Holds z.2) (g : Grew lo hi z l r) : w.pts lo l r = w.pts hi l r := by
  unfold Win.pts
  rw [g.eq, ← List.erase_filter, List.erase_of_not_mem]
  simp [h]

theorem step_sorted {add : Bool} (st : Step add X X' lo hi z l r) : Sorted X' ∧ ∀ w : Win, ¬ w.Holds z.2 → w.pts X' l r = w.pts X l r := by
  obtain ⟨g, e, e'⟩ := st
  cases add
  · obtain rfl : lo = X' := e
    obtain rfl : hi = X := e'
    exact ⟨S6.sorted_lo g, fun w h => pts_far h g⟩
  · obtain rfl : lo = X := e
    obtain rfl : hi = X' := e'
    exact ⟨g.sorted, fun w h => (pts_far h g).symm⟩

theorem change_short {d : ℤ → Run ℤ} {add : Bool} {s : τ} (es : ρ.short = some s) (k : ρ.win.k = 0) :
    (changeS K d z add ρ).val = (⟨ρ.win, some (K.short.event d z add s).val.1, ρ.layers.map fun x => (K.long.event d z add x).val.1⟩,
      ⟨ρ.win, some (K.short.event d z add s).val.2.1, ρ.layers.map fun x => (K.long.event d z add x).val.2.1⟩,
      ⟨ρ.win, (K.short.event d z add s).val.2.2, ρ.layers.map fun x => (K.long.event d z add x).val.2.2⟩) ∧
    (changeS K d z add ρ).cost = (traverseL (K.long.event d z add) ρ.layers).cost + (K.short.event d z add s).cost + 3 * ρ.layers.length + 4 := by
  simp only [changeS, val_bind, cost_bind, es, k, ite_true, val_pure, cost_pure, cost_tick, val_traverseL, val_mapL, cost_mapL, List.map_map,
    List.length_map]
  exact ⟨rfl, by omega⟩

theorem change_long {d : ℤ → Run ℤ} {add : Bool} (k : ρ.win.k ≠ 0) :
    (changeS K d z add ρ).val = (⟨ρ.win, none, ρ.layers.map fun x => (K.long.event d z add x).val.1⟩,
      ⟨ρ.win, none, ρ.layers.map fun x => (K.long.event d z add x).val.2.1⟩, ⟨ρ.win, [], ρ.layers.map fun x => (K.long.event d z add x).val.2.2⟩) ∧
    (changeS K d z add ρ).cost = (traverseL (K.long.event d z add) ρ.layers).cost + 3 * ρ.layers.length + 4 := by
  cases es : ρ.short <;>
  · simp only [changeS, val_bind, cost_bind, es, k, ite_false, val_pure, cost_pure, cost_tick, val_traverseL, val_mapL, cost_mapL, List.map_map,
      List.length_map]
    exact ⟨rfl, by omega⟩

section
variable (hT : 1 ≤ T) (hL : LongGood K.long K.half long P₃ T n l r) (hS : ShortPartGood K.short short P₄ T n l r)
include hT hL hS

theorem good_far {add : Bool} (h : Good long short T c l r ω Y V D X age ρ) (st : Step add X X' lo hi z l r) (far : ¬ ρ.win.Holds z.2) :
    Good long short T c l r ω Y (insert z.2 V) D X' age ρ := by
  obtain ⟨so, same⟩ := step_sorted st
  refine ⟨fun k => ?_, h.2.1, fun q s hs => ?_⟩
  · obtain ⟨s, m, a, le, i⟩ := h.1 k
    refine ⟨s, m, a, le, ?_⟩
    rw [filter_far far]
    exact ((hS hT).2 s _ 0 i).1 X' so (same _ far)
  · obtain ⟨ps, li, a, le, i⟩ := h.2.2 q s hs
    refine ⟨ps, li, a, le, ?_⟩
    rw [filter_far far]
    exact ((hL.1 hT).2 s _ 0 i).1 X' so (same _ far)

theorem admit_spec {d : ℤ → Run ℤ} (hd : Reads D d κ) (hf : Fit n y) (ha : age < T) (h : Good long short T c l r ω Y V D X age ρ)
    (hy : ρ.win.Holds y) : (admitS K d y ρ).val.win = ρ.win ∧ Good long short T c l r ω Y (insert y V) D X (age + 1) (admitS K d y ρ).val ∧
      (admitS K d y ρ).cost ≤ (P₃.unit n κ * (T + 1) + 1) * R + P₄.unit n κ * (T + 1) + 2 := by
  have cl := cost_traverseL_le (K.long.admit d y) ρ.layers (P₃.unit n κ * (T + 1)) fun x hx => by
    obtain ⟨q, hq⟩ := mem_layer h.2.1 hx
    obtain ⟨ps, li, a, le, i⟩ := h.2.2 q x hq
    exact (((hL.1 hT).2 x _ κ i).2.2.2.1 d y hd (le.trans_lt ha) hy hf).2
  rw [h.2.1] at cl
  have good : ∀ (q : Fin R) s, ((traverseL (K.long.admit d y) ρ.layers).val)[q.val]? = some s → ∃ ps, Listed ρ.win Y l r T c ω q ps ∧
      ∃ a ≤ age + 1, long s ⟨ρ.win, (insert y V).filter fun v => ρ.win.Holds v, D, X, ps, a⟩ := by
    intro q s hs
    rw [val_traverseL, List.getElem?_map, Option.map_eq_some_iff] at hs
    obtain ⟨x, hx, rfl⟩ := hs
    obtain ⟨ps, li, a, le, i⟩ := h.2.2 q x hx
    refine ⟨ps, li, a + 1, by omega, ?_⟩
    rw [filter_insert hy]
    exact (((hL.1 hT).2 x _ κ i).2.2.2.1 d y hd (le.trans_lt ha) hy hf).1
  have len : (traverseL (K.long.admit d y) ρ.layers).val.length = R := by rw [val_traverseL, List.length_map, h.2.1]
  unfold admitS
  simp only [val_bind, cost_bind, cost_tick]
  by_cases k : ρ.win.k = 0
  · obtain ⟨s, m, a, le, i⟩ := h.1 k
    have e : ρ.short = some s := m
    obtain ⟨i', c'⟩ := ((hS hT).2 s _ κ i).2.2.2.1 d y hd (le.trans_lt ha) hy hf
    simp only [e, k, ite_true, val_bind, cost_bind, val_pure, cost_pure]
    refine ⟨trivial, ⟨fun _ => ⟨_, rfl, a + 1, by omega, ?_⟩, len, good⟩, by omega⟩
    simp only [filter_insert hy]
    exact i'
  · cases ρ.short with
    | none => exact ⟨rfl, ⟨fun k' => absurd k' k, len, good⟩, by simp only [cost_pure]; omega⟩
    | some s =>
      simp only [k, ite_false, val_pure, cost_pure]
      exact ⟨trivial, ⟨fun k' => absurd k' k, len, good⟩, by omega⟩

theorem change_spec {d : ℤ → Run ℤ} {add : Bool} (hd : Reads D d κ) (hf : Fit n z.2) (ha : age < T)
    (h : Good long short T c l r ω Y V D X age ρ) (st : Step add X X' lo hi z l r) (hy : ρ.win.Holds z.2) (hV : z.2 ∈ V)
    (hN : ∀ q ps, Listed ρ.win Y l r T c ω q ps → T + (ps.length + 1) * (1 + 2 ^ ρ.win.k) ≤ N) :
    let e := changeS K d z add ρ
    (e.val.1.win = ρ.win ∧ e.val.2.1.win = ρ.win ∧ e.val.2.2.win = ρ.win) ∧ Good long short T c l r ω Y V D X age e.val.1 ∧
      Good long short T c l r ω Y V D X' (age + 1) e.val.2.1 ∧ Told T c l r ω Y lo hi (P₄.unit n 0 * T) e.val.2.2 ∧
      e.cost ≤ (P₃.unit n κ * N + 4) * R + P₄.unit n κ * (T + 2) + 5 := by
  intro e
  have zU : z.2 ∈ V.filter fun v => ρ.win.Holds v := Finset.mem_filter.mpr ⟨hV, hy⟩
  have cl := cost_traverseL_le (K.long.event d z add) ρ.layers (P₃.unit n κ * N) fun x hx => by
    obtain ⟨q, hq⟩ := mem_layer h.2.1 hx
    obtain ⟨ps, li, a, le, i⟩ := h.2.2 q x hq
    exact (((hL.1 hT).2 x _ κ i).2.2.2.2 d X' lo hi z add hd (le.trans_lt ha) hy hf zU st).2.2.2.trans (Nat.mul_le_mul_left _ (hN q ps li))
  rw [h.2.1] at cl
  have old : ∀ (q : Fin R) s, (ρ.layers.map fun x => (K.long.event d z add x).val.1)[q.val]? = some s → ∃ ps, Listed ρ.win Y l r T c ω q ps ∧
      ∃ a ≤ age, long s ⟨ρ.win, V.filter fun v => ρ.win.Holds v, D, X, ps, a⟩ := by
    intro q s hs
    rw [List.getElem?_map, Option.map_eq_some_iff] at hs
    obtain ⟨x, hx, rfl⟩ := hs
    obtain ⟨ps, li, a, le, i⟩ := h.2.2 q x hx
    exact ⟨ps, li, a, le, (((hL.1 hT).2 x _ κ i).2.2.2.2 d X' lo hi z add hd (le.trans_lt ha) hy hf zU st).1⟩
  have new : ∀ (q : Fin R) s, (ρ.layers.map fun x => (K.long.event d z add x).val.2.1)[q.val]? = some s → ∃ ps, Listed ρ.win Y l r T c ω q ps ∧
      ∃ a ≤ age + 1, long s ⟨ρ.win, V.filter fun v => ρ.win.Holds v, D, X', ps, a⟩ := by
    intro q s hs
    rw [List.getElem?_map, Option.map_eq_some_iff] at hs
    obtain ⟨x, hx, rfl⟩ := hs
    obtain ⟨ps, li, a, le, i⟩ := h.2.2 q x hx
    exact ⟨ps, li, a + 1, by omega, (((hL.1 hT).2 x _ κ i).2.2.2.2 d X' lo hi z add hd (le.trans_lt ha) hy hf zU st).2.1⟩
  have told : ∀ q : Fin R, ∃ gs ps, (ρ.layers.map fun x => (K.long.event d z add x).val.2.2)[q.val]? = some gs ∧ Listed ρ.win Y l r T c ω q ps ∧
      gs.size = ps.length ∧ ∀ (t : ℕ) p o, ps[t]? = some p → gs[t]? = some o → ∀ j ≥ p.2, ρ.win.Covers p.2 j →
        score hi p (r, j) = score lo p (r, j) + bump o j := by
    intro q
    have lt : q.val < ρ.layers.length := by rw [h.2.1]; exact q.isLt
    obtain ⟨ps, li, a, le, i⟩ := h.2.2 q _ (List.getElem?_eq_getElem lt)
    refine ⟨_, ps, by rw [List.getElem?_map, List.getElem?_eq_getElem lt]; rfl, li, ?_⟩
    exact (((hL.1 hT).2 _ _ κ i).2.2.2.2 d X' lo hi z add hd (le.trans_lt ha) hy hf zU st).2.2.1
  have len := h.2.1
  by_cases k : ρ.win.k = 0
  · obtain ⟨s, m, a, le, i⟩ := h.1 k
    have es : ρ.short = some s := m
    obtain ⟨i₀, i₁, rep, cs⟩ := ((hS hT).2 s _ κ i).2.2.2.2 d X' lo hi z add hd (le.trans_lt ha) hy hf zU st
    simp only [k, List.length_nil, pow_zero] at cs
    obtain ⟨ev, ec⟩ := change_short (K := K) (d := d) (z := z) (add := add) es k
    rw [show e.val = _ from ev, show e.cost = _ from ec, len]
    refine ⟨⟨rfl, rfl, rfl⟩, ⟨fun _ => ⟨_, rfl, a, le, i₀⟩, by simp [len], old⟩, ⟨fun _ => ⟨_, rfl, a + 1, by omega, i₁⟩, by simp [len], new⟩,
      ⟨fun _ => rep, by simp [len], told⟩, ?_⟩
    have : P₄.unit n κ * (T + (0 + 1) * (1 + 1)) = P₄.unit n κ * (T + 2) := by ring
    rw [this] at cs
    have : (P₃.unit n κ * N + 4) * R = (P₃.unit n κ * N + 1) * R + 3 * R := by ring
    omega
  · have : (P₃.unit n κ * N + 4) * R = (P₃.unit n κ * N + 1) * R + 3 * R := by ring
    obtain ⟨ev, ec⟩ := change_long (K := K) (d := d) (z := z) (add := add) k
    rw [show e.val = _ from ev, show e.cost = _ from ec, len]
    exact ⟨⟨rfl, rfl, rfl⟩, ⟨fun k' => absurd k' k, by simp [len], old⟩, ⟨fun k' => absurd k' k, by simp [len], new⟩,
      ⟨fun k' => absurd k' k, by simp [len], told⟩, by omega⟩

end

end DynLIS.CubeOuter.O6
