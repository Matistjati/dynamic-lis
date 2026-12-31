import RangeLIS.Curve.DDefs
import RangeLIS.Curve.TQuota

/-!
# The induction for the interior: the true history, places in it, and their dates

**Paper:** `thm:levels`.

Source: D1–D6.  This file has the frame of the claim: one true history for all groups, and the dates.

| text | here |
|---|---|
| "the actual transcript is the fixed true one" (B3) | `Truth`: points `P`, events `es`, both orientations by `ptsAt`, `evsAt` |
| a group: "a fixed slab over the labels `[d, e]` with its own stream of events" (T4) | `Place`; `Place.own`: its events; `Place.loc D`: how many until the date `D` |
| "for a history that is stopped at the present date" | `History.stop`, `Shows … now` |
| the dates of a child and of its parent | **a date is a number of events of the whole file**, the same for all groups; every group has its own clock `loc`; `Place.In`, `own_le`, `loc_mono`, `Place.date`, `count_loc` |

Two groups, one inside the other, have different clocks, and an event of the parent need not be one of the child.  With global dates nothing is translated between them; each history is read at `loc D` of its own place.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

/-- The history without the events after `N`: no event, no change, the partition of `N`. -/
def History.stop (G : History) (N : ℕ) : History := ⟨G.d, G.e, fun s => if s ≤ N then G.y s else G.d, fun s => G.V (min s N), fun s => G.T (min s N)⟩

theorem Event.same (y : ℤ) (s : ℕ) : ∀ L : List Gen, Event y s L L
  | [] => .nil
  | g :: L => .stay g (Event.same y s L)

/-- A stopped history is a history: `Services.Good` of T5, which speaks of all dates, can be used at the present date. -/
theorem History.Good.stop {G : History} {w : ℕ} (h : G.Good w) (N : ℕ) : (G.stop N).Good w where
  start := by simpa [History.stop] using h.start
  born := by simpa [History.stop] using h.born
  turn s := by
    show Event (if s + 1 ≤ N then G.y (s + 1) else G.d) (s + 1) (G.V (min s N)) (G.V (min (s + 1) N))
    by_cases hs : s + 1 ≤ N
    · rw [if_pos hs, min_eq_left hs, min_eq_left (by omega : s ≤ N)]; exact h.turn s
    · rw [min_eq_right (by omega : N ≤ s + 1), min_eq_right (by omega : N ≤ s)]; exact Event.same _ _ _
  cut s := h.cut _
  names s s' := h.names _ _
  terms s s' := h.terms _ _
  event s := by
    by_cases hs : s + 1 ≤ N
    · obtain ⟨A, h1, h2, h3⟩ := h.event s
      refine ⟨A, h1, ?_, ?_⟩
      · simpa [History.stop, hs] using h2
      · simpa [History.stop, hs, min_eq_left (by omega : s ≤ N)] using h3
    · refine ⟨fun _ _ => False, fun _ _ _ _ _ _ h => h.elim, fun _ _ h => h.elim, 1, Or.inl rfl, fun x j => ⟨fun h => h.elim, fun _ => ?_⟩⟩
      show G.T (min (s + 1) N) x j = G.T (min s N) x j
      rw [min_eq_right (by omega : N ≤ s + 1), min_eq_right (by omega : N ≤ s)]

namespace Ind

open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.PaperText.Below (Pt Ev OneEach OkRun InGrid ptsAt evsAt tr bits)

/-! ### The true history -/

/-- Slots `1 … X`, heights `1 … n`, the points at the date `0`, all events, and the random integers of B3. -/
structure Truth where
  X : ℕ
  n : ℕ
  P : Finset Pt
  es : List Ev
  Q : ℕ
  χ : Fin Q → ℕ

/-- **What is known of it**: valid events, at most `n ^ B` of them, and the sample is dense at every date, for all slabs and spans, in both orientations.  This is the only place of the sample in the induction; `Sample.run_dense` supplies it, and it is the same for all groups at all levels. -/
structure Truth.Ok (W : Truth) (B : ℕ) : Prop where
  pos : 1 ≤ W.n ∧ W.X ≤ 12 * W.n
  one : OneEach W.P
  run : OkRun W.P W.es
  inside : InGrid W.X W.n W.P ∧ ∀ v ∈ W.es, v.InBox 0 W.X 0 W.n
  short : W.es.length ≤ W.n ^ B
  layers : W.Q = Sample.draws B W.n
  dense : Sample.AllDense (Sample.bins W.n) (bits W.n) W.X W.n W.P W.es W.χ

/-! ### Places -/

/-- A group in the history: orientation, slab `(a, b]`, labels `d … e`, and the date of its birth (after the event of that date). -/
structure Place where
  g : Bool
  a : ℤ
  b : ℤ
  d : ℤ
  e : ℤ
  D₀ : ℕ

namespace Place

variable (W : Truth) (I : Place)

/-- The points of the file at a date, in the orientation of the place. -/
def file (D : ℕ) : Finset Pt := ptsAt W.X W.n W.P W.es I.g D

/-- Its points: in the slab, with a height in `(d, e]`. -/
def pop (D : ℕ) : Finset Pt := (I.file W D).filter fun c => (I.a < c.1 ∧ c.1 ≤ I.b) ∧ I.d < c.2 ∧ c.2 ≤ I.e

/-- **The raw scores at a date.** -/
def score (D : ℕ) : Mat := fun x j => (tr (I.file W D) I.a I.b x j : ℤ)

/-- Its events in `(u, t]`. -/
def own (u t : ℕ) : List Ev := (evsAt W.X W.n W.es I.g u t).filter fun v => decide (v.InBox I.a I.b I.d I.e)

/-- **Its clock**: the number of its events from the birth to the date `D`. -/
def loc (D : ℕ) : ℕ := (I.own W I.D₀ D).length

/-- The first date at which the clock is `s`. -/
noncomputable def date (s : ℕ) : ℕ := sInf {D | I.D₀ ≤ D ∧ I.loc W D = s}

structure Ok : Prop where
  slab : 0 ≤ I.a ∧ I.a ≤ I.b ∧ I.b ≤ W.X
  labels : 0 ≤ I.d ∧ I.d ≤ I.e ∧ I.e ≤ W.n
  birth : I.D₀ ≤ W.es.length

/-- The same group in the other orientation. -/
def turn : Place := ⟨!I.g, W.X - I.b, W.X - I.a, W.n - I.e, W.n - I.d, I.D₀⟩

/-- `C` is a group inside `I`, in the same orientation, born during the life of `I`.  A role of D4 in the other orientation is inside `I.turn`. -/
structure In (C I : Place) : Prop where
  same : C.g = I.g
  slab : I.a ≤ C.a ∧ C.b ≤ I.b
  labels : I.d ≤ C.d ∧ C.e ≤ I.e
  birth : I.D₀ ≤ C.D₀

variable {W} {I C : Place} {u v t D D' : ℕ}

/-! ### The dates of a child and of its parent -/

theorem evs_split (h : u ≤ v) (h' : v ≤ t) (g : Bool) : evsAt W.X W.n W.es g u t = evsAt W.X W.n W.es g u v ++ evsAt W.X W.n W.es g v t := by
  have e : (W.es.take t).drop u = (W.es.take v).drop u ++ (W.es.take t).drop v := by
    rw [← List.take_append_drop v (W.es.take t), List.take_take, min_eq_left h']
    by_cases hv : v ≤ W.es.length
    · rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)]
      congr 1
      have e0 : (W.es.take v).drop v = [] := List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
      rw [List.drop_append_of_le_length (by rw [List.length_take]; omega), e0, List.nil_append]
    · have e1 : W.es.take v = W.es := List.take_of_length_le (by omega)
      have e2 : W.es.take t = W.es := List.take_of_length_le (by omega)
      rw [e1, e2, List.drop_eq_nil_of_le (by omega : W.es.length ≤ v)]
      simp only [List.append_nil]
      rw [List.drop_eq_nil_of_le (by omega : W.es.length ≤ v), List.append_nil]
  unfold evsAt
  cases g
  · simpa using e
  · simp [e]

theorem own_split (h : u ≤ v) (h' : v ≤ t) : I.own W u t = I.own W u v ++ I.own W v t := by
  unfold own; rw [evs_split h h', List.filter_append]

/-- The clock counts: from `u` to `t` it advances by the number of events in between. -/
theorem loc_add (h : I.D₀ ≤ u) (h' : u ≤ t) : I.loc W t = I.loc W u + (I.own W u t).length := by
  unfold loc; rw [own_split h h', List.length_append]

theorem loc_mono (h : I.D₀ ≤ u) (h' : u ≤ t) : I.loc W u ≤ I.loc W t := by rw [loc_add h h']; omega

theorem loc_birth : I.loc W I.D₀ = 0 := by
  have : (W.es.take I.D₀).drop I.D₀ = [] := List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
  unfold loc own evsAt; split_ifs <;> simp [this]

/-- **Between two dates a child has no more events than its parent**: every bound `D`, `H`, `k` of the parent holds for each child, and a period of the parent is a part of the child's clock with at most as many events. -/
theorem own_le (h : C.In I) : (C.own W u t).length ≤ (I.own W u t).length := by
  unfold own
  rw [h.same]
  refine (List.Sublist.length_le ?_)
  refine List.monotone_filter_right _ fun v hv => ?_
  have h1 := h.slab
  have h2 := h.labels
  rw [decide_eq_true_eq] at hv ⊢
  unfold PaperText.Below.Ev.InBox at hv ⊢
  omega

end Place

/-! ### The history of a place -/

/-- **`G` is the history of the place `I` until the date `now`, stopped there**: the raw scores at every date, the heights of its events in order. -/
structure Shows (W : Truth) (I : Place) (G : History) (now : ℕ) : Prop where
  ends : G.d = I.d ∧ G.e = I.e
  score : ∀ D, I.D₀ ≤ D → D ≤ now → ∀ x j, I.d ≤ x → x ≤ j → j ≤ I.e → G.T (I.loc W D) x j = I.score W D x j
  heights : ∀ s (h : s < (I.own W I.D₀ now).length), G.y (s + 1) = ((I.own W I.D₀ now)[s]).c.2
  stopped : ∀ s, I.loc W now ≤ s → G.V s = G.V (I.loc W now) ∧ G.T s = G.T (I.loc W now) ∧ (I.loc W now < s → G.y s = G.d)

/-- **The two ways to count agree**: the events that a region or a term `b` sees between two dates, on the clock of the group (T4) and in the file (B3). -/
theorem Shows.count_loc {W : Truth} {I : Place} {G : History} {now : ℕ} (h : Shows W I G now) {b : Box} (hb : I.d ≤ b.r₁ ∧ b.c₂ ≤ I.e) {u t : ℕ} (h1 : I.D₀ ≤ u) (h2 : u ≤ t) (h3 : t ≤ now) :
    G.count b (I.loc W u) (I.loc W t) = ((evsAt W.X W.n W.es I.g u t).filter fun v => decide (v.InBox I.a I.b b.r₁ b.c₂)).length := by
  have e1 : I.own W I.D₀ now = I.own W I.D₀ u ++ (I.own W u t ++ I.own W t now) := by rw [Place.own_split h1 (h2.trans h3), Place.own_split h2 h3]
  have e2 := Place.loc_add h1 h2 (W := W) (I := I)
  have e3 : (List.range' (I.loc W u + 1) (I.loc W t - I.loc W u)).map G.y = (I.own W u t).map fun v => v.c.2 := by
    refine List.ext_getElem (by simp only [List.length_map, List.length_range']; omega) fun k k1 k2 => ?_
    rw [List.length_map] at k2
    have k3 : I.loc W u + k < (I.own W I.D₀ now).length := by rw [e1, List.length_append, List.length_append]; unfold Place.loc; omega
    rw [List.getElem_map, List.getElem_map, List.getElem_range', show I.loc W u + 1 + 1 * k = I.loc W u + k + 1 by ring, h.heights _ k3]
    congr 2
    simp only [e1]
    rw [List.getElem_append_right (by unfold Place.loc; omega), List.getElem_append_left (by unfold Place.loc; omega)]
    congr 1
    unfold Place.loc; omega
  have e4 : G.count b (I.loc W u) (I.loc W t) = ((List.range' (I.loc W u + 1) (I.loc W t - I.loc W u)).map G.y).countP fun y => decide (b.Sees y) := by
    unfold History.count; rw [List.countP_map]; rfl
  rw [e4, e3, List.countP_map, List.countP_eq_length_filter]
  unfold Place.own
  rw [List.filter_filter]
  congr 1
  refine List.filter_congr fun v _ => ?_
  rw [Bool.eq_iff_iff]
  simp only [Function.comp, Bool.and_eq_true, decide_eq_true_eq]
  unfold Box.Sees PaperText.Below.Ev.InBox
  omega

end Ind
end RangeLIS.Curve
