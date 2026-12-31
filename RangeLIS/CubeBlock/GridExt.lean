module

public import RangeLIS.CubeBlock.GridCut

/-!
# Continued scores with weights

A score is continued to pairs that are not comparable by minus the excess. Here positions and keys may have weights: `Wt L φ ψ` says that
`φ` and `ψ` count the positions and the keys whose labels are in `L`. With all labels this is `ext` (`ext_eq`). With fewer labels it is the score
after all rows and columns outside `L` have been deleted from the grid; so nothing has to be renumbered (`ProductStmt`, file `GridProduct`).

For a grid with all its labels in `L`:
* `lipX`, `lipY`: a slab contributes at most its weight to a chain;
* `wext_monge`: the Monge property for all pairs, comparable or not (cases on which crossed pairs are comparable, both: `grid_monge`).

The triangle inequality `wext_join` is in `GridSplit`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K1

open WaveLIS DirectLIS CubeOuter

/-- `φ` counts the positions and `ψ` the keys with a label in `L`, up to a constant. -/
structure Wt (L : Set (Bool × ℤ)) (φ ψ : ℤ → ℤ) : Prop where
  inX : ∀ x, (false, x) ∈ L → φ x = φ (x - 1) + 1
  outX : ∀ x, (false, x) ∉ L → φ x = φ (x - 1)
  inY : ∀ y, (true, y) ∈ L → ψ y = ψ (y - 1) + 1
  outY : ∀ y, (true, y) ∉ L → ψ y = ψ (y - 1)

/-- All points of `Z` have both labels in `L`. -/
def Inside (L : Set (Bool × ℤ)) (Z : Grid) : Prop := ∀ z ∈ Z, (false, z.1) ∈ L ∧ (true, z.2) ∈ L

def wext (φ ψ : ℤ → ℤ) (Z : Grid) (u v : Point) : ℤ := score Z u v - max 0 (φ u.1 - φ v.1) - max 0 (ψ u.2 - ψ v.2)

theorem wt_id : Wt Set.univ id id := ⟨fun _ _ => by simp, fun _ h => (h trivial).elim, fun _ _ => by simp, fun _ h => (h trivial).elim⟩

theorem inside_univ (Z : Grid) : Inside Set.univ Z := fun _ _ => ⟨trivial, trivial⟩

variable {L : Set (Bool × ℤ)} {φ ψ : ℤ → ℤ} {Z : Grid} {p q u v m : Point}

private theorem mono_of_step {f : ℤ → ℤ} (h : ∀ x, f (x - 1) ≤ f x) {a b : ℤ} (ab : a ≤ b) : f a ≤ f b := by
  induction b, ab using Int.leInduction with
  | base => exact le_rfl
  | succ b _ ih => exact ih.trans (by simpa using h (b + 1))

theorem Wt.monoX (w : Wt L φ ψ) {a b : ℤ} (ab : a ≤ b) : φ a ≤ φ b := by
  classical
  refine mono_of_step (fun x => ?_) ab
  by_cases k : (false, x) ∈ L
  · rw [w.inX x k]; omega
  · rw [w.outX x k]

theorem Wt.monoY (w : Wt L φ ψ) {a b : ℤ} (ab : a ≤ b) : ψ a ≤ ψ b := by
  classical
  refine mono_of_step (fun x => ?_) ab
  by_cases k : (true, x) ∈ L
  · rw [w.inY x k]; omega
  · rw [w.outY x k]

/-! ### Scores of rectangles -/

theorem score_nonneg (Z : Grid) (p q : Point) : 0 ≤ score Z p q := Int.natCast_nonneg _

theorem score_zero (h : ¬ Dom p q) : score Z p q = 0 := by
  unfold score
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro z _ i
    have j := of_decide_eq_true i
    exact h ⟨by omega, by omega⟩

theorem ext_eq (Z : Grid) (u v : Point) : ext Z u v = wext id id Z u v := by
  unfold ext wext
  split_ifs with h
  · have a := h.1
    have b := h.2
    simp only [id]
    omega
  · rw [score_zero (fun d => h ⟨d.1.le, d.2.le⟩)]
    simp only [id]
    omega

theorem score_mono (hZ : Sorted Z) {p' q' : Point} (h : ∀ z ∈ Z, Dom p z → z ≤ q → Dom p' z ∧ z ≤ q') : score Z p q ≤ score Z p' q' := by
  obtain ⟨C, hC, e⟩ := realize hZ p q
  rw [e]
  exact fits_le hZ ⟨hC.1, fun z hz => ⟨(hC.2 z hz).1, h z (hC.2 z hz).1 (hC.2 z hz).2.1 (hC.2 z hz).2.2⟩⟩

/-- Increasing integers in `(a, b]`, each with weight one. -/
private theorem slab_length {f : ℤ → ℤ} (mono : ∀ a b, a ≤ b → f a ≤ f b) (l : List ℤ) : ∀ a b : ℤ, a ≤ b → l.Pairwise (· < ·) →
    (∀ x ∈ l, a < x ∧ x ≤ b ∧ f x = f (x - 1) + 1) → (l.length : ℤ) ≤ f b - f a := by
  induction l with
  | nil => intro a b ab _ _; have := mono a b ab; simp only [List.length_nil, Nat.cast_zero]; omega
  | cons x l ih =>
    intro a b ab hl h
    obtain ⟨xl, rest⟩ := List.pairwise_cons.mp hl
    obtain ⟨ax, xb, fx⟩ := h x (List.mem_cons_self ..)
    have r := ih x b xb rest (fun y hy => ⟨xl y hy, (h y (List.mem_cons_of_mem _ hy)).2⟩)
    have := mono a (x - 1) (by omega)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

/-- A vertical slab `a < x ≤ b` contributes at most its weight. -/
theorem lipX (hZ : Sorted Z) (w : Wt L φ ψ) (hL : Inside L Z) (p q : Point) {a b : ℤ} (ab : a ≤ b) :
    score Z p q ≤ score Z p (a, q.2) + (φ b - φ a) + score Z (b, p.2) q := by
  obtain ⟨C, hC, e⟩ := realize hZ p q
  let f := fun z : Point => decide (z.1 ≤ a)
  let g := fun z : Point => decide (z.1 ≤ b)
  have c₁ := List.length_eq_length_filter_add (l := C) f
  have c₂ := List.length_eq_length_filter_add (l := C.filter (!f ·)) g
  have h₁ : ((C.filter f).length : ℤ) ≤ score Z p (a, q.2) := fits_le hZ ⟨hC.1.filter _, fun z hz => by
    obtain ⟨hz, k⟩ := List.mem_filter.mp hz
    obtain ⟨i, j, l⟩ := hC.2 z hz
    exact ⟨i, j, of_decide_eq_true k, l.2⟩⟩
  have h₃ : (((C.filter (!f ·)).filter (!g ·)).length : ℤ) ≤ score Z (b, p.2) q := fits_le hZ ⟨(hC.1.filter _).filter _, fun z hz => by
    obtain ⟨hz, k⟩ := List.mem_filter.mp hz
    obtain ⟨i, j, l⟩ := hC.2 z (List.mem_of_mem_filter hz)
    have k' : ¬ z.1 ≤ b := by simpa [g] using k
    exact ⟨i, ⟨by change b < z.1; omega, j.2⟩, l⟩⟩
  have h₂ : (((C.filter (!f ·)).filter g).length : ℤ) ≤ φ b - φ a := by
    have := slab_length (f := φ) (fun _ _ => w.monoX) (((C.filter (!f ·)).filter g).map Prod.fst) a b ab
      (((hC.1.filter _).filter _).map Prod.fst (fun _ _ d => d.1)) (fun x hx => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        obtain ⟨hz, k⟩ := List.mem_filter.mp hz
        obtain ⟨hz, k'⟩ := List.mem_filter.mp hz
        have k'' : ¬ z.1 ≤ a := by simpa [f] using k'
        exact ⟨by omega, of_decide_eq_true k, w.inX _ (hL z (hC.2 z hz).1).1⟩)
    simpa using this
  omega

/-- A horizontal slab `a < y ≤ b` contributes at most its weight. -/
theorem lipY (hZ : Sorted Z) (w : Wt L φ ψ) (hL : Inside L Z) (p q : Point) {a b : ℤ} (ab : a ≤ b) :
    score Z p q ≤ score Z p (q.1, a) + (ψ b - ψ a) + score Z (p.1, b) q := by
  obtain ⟨C, hC, e⟩ := realize hZ p q
  let f := fun z : Point => decide (z.2 ≤ a)
  let g := fun z : Point => decide (z.2 ≤ b)
  have c₁ := List.length_eq_length_filter_add (l := C) f
  have c₂ := List.length_eq_length_filter_add (l := C.filter (!f ·)) g
  have h₁ : ((C.filter f).length : ℤ) ≤ score Z p (q.1, a) := fits_le hZ ⟨hC.1.filter _, fun z hz => by
    obtain ⟨hz, k⟩ := List.mem_filter.mp hz
    obtain ⟨i, j, l⟩ := hC.2 z hz
    exact ⟨i, j, l.1, of_decide_eq_true k⟩⟩
  have h₃ : (((C.filter (!f ·)).filter (!g ·)).length : ℤ) ≤ score Z (p.1, b) q := fits_le hZ ⟨(hC.1.filter _).filter _, fun z hz => by
    obtain ⟨hz, k⟩ := List.mem_filter.mp hz
    obtain ⟨i, j, l⟩ := hC.2 z (List.mem_of_mem_filter hz)
    have k' : ¬ z.2 ≤ b := by simpa [g] using k
    exact ⟨i, ⟨j.1, by change b < z.2; omega⟩, l⟩⟩
  have h₂ : (((C.filter (!f ·)).filter g).length : ℤ) ≤ ψ b - ψ a := by
    have := slab_length (f := ψ) (fun _ _ => w.monoY) (((C.filter (!f ·)).filter g).map Prod.snd) a b ab
      (((hC.1.filter _).filter _).map Prod.snd (fun _ _ d => d.2)) (fun x hx => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        obtain ⟨hz, k⟩ := List.mem_filter.mp hz
        obtain ⟨hz, k'⟩ := List.mem_filter.mp hz
        have k'' : ¬ z.2 ≤ a := by simpa [f] using k'
        exact ⟨by omega, of_decide_eq_true k, w.inY _ (hL z (hC.2 z hz).1).2⟩)
    simpa using this
  omega

/-! ### Monge for all pairs -/

/-- The Monge property of continued scores. No pair has to be comparable. -/
theorem wext_monge (hZ : Sorted Z) (w : Wt L φ ψ) (hL : Inside L Z) (hs : NW p u) (ht : NW q v) :
    wext φ ψ Z p v + wext φ ψ Z u q ≤ wext φ ψ Z p q + wext φ ψ Z u v := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  simp only [NW] at hs ht
  have a₁ := w.monoX hs.1
  have a₂ := w.monoY hs.2
  have a₃ := w.monoX ht.1
  have a₄ := w.monoY ht.2
  have n₁ := score_nonneg Z (p1, p2) (q1, q2)
  have n₂ := score_nonneg Z (u1, u2) (v1, v2)
  unfold wext
  by_cases x : p1 ≤ v1 <;> by_cases y : u2 ≤ q2
  · have := (grid_monge hZ (p := (p1, p2)) (q := (q1, q2)) (u := (u1, u2)) (v := (v1, v2)) hs ht ⟨x, by change p2 ≤ v2; omega⟩
      ⟨by change u1 ≤ q1; omega, y⟩).2.2
    have b₁ := w.monoX x
    have b₂ := w.monoY y
    simp only
    omega
  · have z : score Z (u1, u2) (q1, q2) = 0 := score_zero (fun d => y (le_of_lt d.2))
    by_cases o : p2 ≤ v2
    swap
    · have z' : score Z (p1, p2) (v1, v2) = 0 := score_zero (fun d => o (le_of_lt d.2))
      have o' := w.monoY (show v2 ≤ p2 by omega)
      simp only
      omega
    have l := lipY hZ w hL (p1, p2) (v1, v2) (a := max p2 q2) (b := min u2 v2) (by omega)
    have l₁ : score Z (p1, p2) (v1, max p2 q2) ≤ score Z (p1, p2) (q1, q2) := score_mono hZ (fun r _ i j => by
      have i₁ := i.1; have i₂ := i.2; have j₁ := j.1; have j₂ := j.2
      simp only at i₁ i₂ j₁ j₂
      exact ⟨i, by change r.1 ≤ q1; omega, by change r.2 ≤ q2; omega⟩)
    have l₂ : score Z (p1, min u2 v2) (v1, v2) ≤ score Z (u1, u2) (v1, v2) := score_mono hZ (fun r _ i j => by
      have i₁ := i.1; have i₂ := i.2; have j₁ := j.1; have j₂ := j.2
      simp only at i₁ i₂ j₁ j₂
      exact ⟨⟨by change u1 < r.1; omega, by change u2 < r.2; omega⟩, j⟩)
    have b₁ := w.monoX x
    have b₂ := w.monoY (show q2 ≤ u2 by omega)
    rcases le_total p2 q2 with c | c <;> rcases le_total u2 v2 with d | d <;>
      simp only [max_eq_right c, max_eq_left c, min_eq_left d, min_eq_right d] at l l₁ l₂ <;>
      have c' := w.monoY c <;> have d' := w.monoY d <;> simp only at * <;> omega
  · have z : score Z (p1, p2) (v1, v2) = 0 := score_zero (fun d => x (le_of_lt d.1))
    by_cases o : u1 ≤ q1
    swap
    · have z' : score Z (u1, u2) (q1, q2) = 0 := score_zero (fun d => o (le_of_lt d.1))
      have o' := w.monoX (show q1 ≤ u1 by omega)
      simp only
      omega
    have l := lipX hZ w hL (u1, u2) (q1, q2) (a := max u1 v1) (b := min p1 q1) (by omega)
    have l₁ : score Z (u1, u2) (max u1 v1, q2) ≤ score Z (u1, u2) (v1, v2) := score_mono hZ (fun r _ i j => by
      have i₁ := i.1; have i₂ := i.2; have j₁ := j.1; have j₂ := j.2
      simp only at i₁ i₂ j₁ j₂
      exact ⟨i, by change r.1 ≤ v1; omega, by change r.2 ≤ v2; omega⟩)
    have l₂ : score Z (min p1 q1, u2) (q1, q2) ≤ score Z (p1, p2) (q1, q2) := score_mono hZ (fun r _ i j => by
      have i₁ := i.1; have i₂ := i.2; have j₁ := j.1; have j₂ := j.2
      simp only at i₁ i₂ j₁ j₂
      exact ⟨⟨by change p1 < r.1; omega, by change p2 < r.2; omega⟩, j⟩)
    have b₁ := w.monoY y
    have b₂ := w.monoX (show v1 ≤ p1 by omega)
    rcases le_total u1 v1 with c | c <;> rcases le_total p1 q1 with d | d <;>
      simp only [max_eq_right c, max_eq_left c, min_eq_left d, min_eq_right d] at l l₁ l₂ <;>
      have c' := w.monoX c <;> have d' := w.monoX d <;> simp only at * <;> omega
  · have z₁ : score Z (u1, u2) (q1, q2) = 0 := score_zero (fun d => y (le_of_lt d.2))
    have z₂ : score Z (p1, p2) (v1, v2) = 0 := score_zero (fun d => x (le_of_lt d.1))
    simp only
    omega

end DynLIS.CubeBlock.K1
