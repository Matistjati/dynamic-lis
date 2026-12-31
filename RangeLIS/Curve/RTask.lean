import RangeLIS.Curve.RShift
import RangeLIS.Curve.RBatch

/-!
# R3, one midpoint: `taskT` is right, and its price

**Paper:** `lem:new-maxima`.

`TaskIs`: the invariant of the text.  "At a node with parent argument `y` the inherited old optimizer has weights `b + D(·, y)` on `I`, allowing a stored scalar. With the old matrix, throughout the node's argument range, `l` strictly beats all earlier sites and `r` weakly beats all later sites."
Here `D(·, y)` on `I = [l, r]` is a function `g` given by the pieces `v.old`; strict and weak are `δ` and `1 - δ` with `δ = slackOf top`.

`taskT_move`: "add `D(π(p), x) - D(π(p), y)` to all weights. … The two exterior comparisons are unchanged. … The old optimum at `x` now gives the true new winner and score."
`taskT_spec`: the two parts are tasks again.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf (Dual.sign Dual.exists_top)
open RangeLIS.BelowHalf.Store (Splits)

variable {σ : Type}

/-- One problem: a rectangle, its weights and its new maxima. -/
structure Prob where
  r₀ : ℤ
  r₁ : ℤ
  c₀ : ℤ
  c₁ : ℤ
  b : ℤ → ℤ
  G' : ℤ → ℤ

def Prob.shape (X : Prob) : Shape := full X.r₀ X.r₁ X.c₀ X.c₁

/-- `q` is the least or the greatest new winner at `j`. -/
def Prob.New (X : Prob) (M' : Mat) (top : Bool) (j q : ℤ) : Prop := Extreme top {p | Wins X.shape X.b M' X.G' p j} q

/-- The answer `a` to the requested column `j` is right. -/
def Prob.Answer (X : Prob) (M' : Mat) (top : Bool) (j : ℤ) (a : ℤ × ℤ) : Prop := a.1 = X.G' j ∧ X.New M' top j a.2

structure Prob.Good (X : Prob) (M M' : Mat) : Prop where
  rows : X.r₀ ≤ X.r₁
  cols : X.c₀ ≤ X.c₁
  old : Rising X.shape M
  new : Rising X.shape M'
  top : Top X.shape X.b M' X.G'

/-- **The invariant of a task**, for the problem `X`. -/
structure TaskIs (M M' : Mat) (κ : ℕ) (top : Bool) (X : Prob) (v : Task σ) : Prop where
  good : X.Good M M'
  hi : v.hi = X.r₁
  cols : X.c₀ ≤ v.a ∧ v.a ≤ v.b ∧ v.b ≤ X.c₁
  mem : ∀ j ∈ v.xs, v.a ≤ j ∧ j ≤ v.b
  sorted : v.xs.Pairwise (· ≤ ·)
  rows : X.r₀ ≤ v.l ∧ v.l ≤ v.r ∧ v.r ≤ X.r₁
  /-- the wanted winners are in the bracket -/
  win : ∀ j q, v.a ≤ j → j ≤ v.b → X.New M' top j q → v.l ≤ q ∧ q ≤ v.r
  ver : ∃ I w g, v.O.Good X.shape M κ I ∧ I v.s w ∧ Splits g v.r v.l v.old ∧ (∀ p, v.l ≤ p → p ≤ v.r → w p + v.c = X.b p + g p) ∧
    ∀ j, v.a ≤ j → j ≤ v.b → (∀ p, X.r₀ ≤ p → p < v.l → w p + M p j + slackOf top ≤ w v.l + M v.l j) ∧
      ∀ p, v.r < p → p ≤ X.r₁ → w p + M p j + (1 - slackOf top) ≤ w v.r + M v.r j

/-- The variation of a list of pieces. -/
def swing (P : List Piece) : ℕ := climb P (headV P)

theorem swing_eq {g : ℤ → ℤ} {l r : ℤ} {P : List Piece} (h : l ≤ r) (H : Splits g r l P) : swing P = vary g l r := by
  rw [swing, climb_eq H h, splits_head h H, sub_self]; simp

variable {M M' : Mat} {κ : ℕ} {top : Bool} {X : Prob} {v : Task σ} {P : List Piece}

/-- The new version. -/
def moved (v : Task σ) (P : List Piece) : Steps σ := do
  let s₁ ← jumpsT v.O v.hi false v.s (headV P) P
  jumpsT v.O v.hi true s₁ (headV v.old) v.old

theorem taskT_move (h : TaskIs M M' κ top X v) (hP : Splits (fun p => M' p ((v.a + v.b) / 2) - M p ((v.a + v.b) / 2)) v.r v.l P) :
    let x := (v.a + v.b) / 2
    let c := v.c + headV P - headV v.old
    let o := v.O.ask (moved v P).val x
    let q := if top then o.val.2.2 else o.val.2.1
    (moved v P).cost ≤ (swing P + swing v.old) * (κ + 1) + 2 * P.length + 2 * v.old.length + 2 ∧ o.cost ≤ κ ∧ X.Answer M' top x (o.val.1 + c, q) ∧
      ∃ I w, v.O.Good X.shape M κ I ∧ I (moved v P).val w ∧ (∀ p, v.l ≤ p → p ≤ v.r → w p + c = X.b p + (M' p x - M p x)) ∧
        (∀ j, v.a ≤ j → j ≤ v.b → (∀ p, X.r₀ ≤ p → p < v.l → w p + M p j + slackOf top ≤ w v.l + M v.l j) ∧
          ∀ p, v.r < p → p ≤ X.r₁ → w p + M p j + (1 - slackOf top) ≤ w v.r + M v.r j) ∧
        ∀ p, X.r₀ ≤ p → p ≤ X.r₁ → (p < q → w p + M p x + slackOf top ≤ w q + M q x) ∧ (q < p → w p + M p x + (1 - slackOf top) ≤ w q + M q x) := by
  intro x c o q
  obtain ⟨I, w, g, hO, hw, hg, hin, hout⟩ := h.ver
  have hr := h.rows
  have hc := h.cols
  have hx : v.a ≤ x ∧ x ≤ v.b := by simp only [x]; omega
  have hh := h.hi
  obtain ⟨⟨w₁, a1, a2⟩, a3⟩ := jumpsT_spec hO.shift v.hi false hr.2.1 hP hw
  obtain ⟨⟨w₂, a4, a5⟩, a6⟩ := jumpsT_spec hO.shift v.hi true hr.2.1 hg a1
  have e : ∀ p, p ≤ X.r₁ → w₂ p = w p + ((M' (max v.l (min p v.r)) x - M (max v.l (min p v.r)) x) - (M' v.l x - M v.l x)) - (g (max v.l (min p v.r)) - g v.l) := fun p hp => by
    rw [a5 p (by omega), a2 p (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  have hc' : c = v.c + (M' v.l x - M v.l x) - g v.l := by simp only [c]; rw [splits_head hr.2.1 hP, splits_head hr.2.1 hg]
  have inside : ∀ p, v.l ≤ p → p ≤ v.r → w₂ p + c = X.b p + (M' p x - M p x) := fun p h1 h2 => by
    have := hin p h1 h2
    rw [e p (by omega), hc', max_eq_right (by omega), min_eq_left h2]; linarith
  have outside : ∀ j, v.a ≤ j → j ≤ v.b → (∀ p, X.r₀ ≤ p → p < v.l → w₂ p + M p j + slackOf top ≤ w₂ v.l + M v.l j) ∧
      ∀ p, v.r < p → p ≤ X.r₁ → w₂ p + M p j + (1 - slackOf top) ≤ w₂ v.r + M v.r j := fun j h1 h2 => by
    refine ⟨fun p h3 h4 => ?_, fun p h3 h4 => ?_⟩
    · have := (hout j h1 h2).1 p h3 h4
      rw [e p (by omega), e v.l (by omega), max_eq_left (by omega), max_eq_left (by omega)]; linarith
    · have := (hout j h1 h2).2 p h3 h4
      rw [e p (by omega), e v.r (by omega), min_eq_right (by omega), min_eq_right le_rfl]; linarith
  -- the old optimum with the new weights
  obtain ⟨G₂, hG₂⟩ := Dual.exists_top (S := X.shape) (full_good h.good.cols) (by simp only [Prob.shape, full]; have := h.good.rows; omega) w₂ M
  obtain ⟨o1, o2, o3, o4⟩ := hO.ask _ _ _ a4 hG₂ x (col_full.2 (by omega))
  have hq : Extreme top {p | Wins X.shape w₂ M G₂ p x} q := by
    cases top
    · exact o2
    · exact o3
  obtain ⟨q1, q2, q3⟩ := extreme_best hG₂ hq
  -- it lies in the bracket
  have q4 : v.l ≤ q := by
    by_contra lt
    have h1 := (outside x hx.1 hx.2).1 q q1.1 (by omega)
    have h2 := (q3 v.l (by omega) (by omega)).2 (by omega)
    omega
  have q5 : q ≤ v.r := by
    by_contra lt
    have h1 := (outside x hx.1 hx.2).2 q (by omega) q1.2
    have h2 := (q3 v.r (by omega) (by omega)).1 (by omega)
    omega
  -- it is the new winner
  obtain ⟨z, hz⟩ := exists_extreme h.good.rows h.good.cols h.good.top top (j := x) (by omega)
  obtain ⟨z1, z2, z3⟩ := extreme_best h.good.top hz
  have z4 := h.win x z hx.1 hx.2 hz
  have eq : q = z := by
    have i1 := inside q q4 q5
    have i2 := inside z z4.1 z4.2
    rcases lt_trichotomy q z with lt | rfl | lt
    · have h1 := (z3 q q1.1 q1.2).1 lt
      have h2 := (q3 z z1.1 z1.2).2 lt
      omega
    · rfl
    · have h1 := (z3 q q1.1 q1.2).2 lt
      have h2 := (q3 z z1.1 z1.2).1 lt
      omega
  have val : o.val.1 + c = X.G' x := by
    have i1 := inside q q4 q5
    have : o.val.1 = G₂ x := o1
    rw [this, ← q2, ← z2, ← eq]; linarith
  refine ⟨?_, o4, ⟨val, by rw [show (o.val.1 + c, q).2 = z from eq]; exact hz⟩, I, w₂, hO, a4, inside, outside, q3⟩
  · have b1 := swing_eq hr.2.1 hP
    have b2 := swing_eq hr.2.1 hg
    simp only [moved, cost_bind]
    rw [b1, b2, Nat.add_mul]; omega

/-- A sorted list is cut at a column by two filters. -/
theorem filter_cut (x : ℤ) : ∀ {xs : List ℤ}, xs.Pairwise (· ≤ ·) → xs.filter (fun j => decide (j ≤ x)) ++ xs.filter (fun j => decide (x < j)) = xs
  | [], _ => rfl
  | y :: xs, h => by
    rw [List.pairwise_cons] at h
    have ih := filter_cut x h.2
    by_cases c : y ≤ x
    · rw [List.filter_cons_of_pos (by simpa using c), List.filter_cons_of_neg (by simpa using c), List.cons_append, ih]
    · have e1 : xs.filter (fun j => decide (j ≤ x)) = [] := List.filter_eq_nil_iff.2 fun j hj => by have := h.1 j hj; simp only [decide_eq_true_eq]; omega
      rw [List.filter_cons_of_neg (by simpa using c), List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega), e1]
      rw [e1] at ih
      exact congrArg (y :: ·) ih

/-- All answers of a task are right, for every problem that it belongs to. -/
def TaskOk (M M' : Mat) (κ : ℕ) (top : Bool) (v : Task σ) (A : List (ℤ × ℤ)) : Prop := ∀ X, TaskIs M M' κ top X v → List.Forall₂ (X.Answer M' top) v.xs A

/-- What is known of a turn of `v`. -/
structure TurnIs (M M' : Mat) (κ : ℕ) (top : Bool) (v : Task σ) (P : List Piece) (t : Turn (Task σ) (List (ℤ × ℤ)) Unit) : Prop where
  fits : Fits (TaskOk M M' κ top) (fun _ => appendL) v t
  own : ∀ A, t = .done A → A.length = v.xs.length
  parts : ∀ x y c, t = .split x y c → (v.a < v.b ∧ v.xs ≠ []) ∧ (∀ X, TaskIs M M' κ top X v → TaskIs M M' κ top X x ∧ TaskIs M M' κ top X y) ∧
    (x.l = v.l ∧ x.r = y.l ∧ y.r = v.r ∧ x.a = v.a ∧ x.b = (v.a + v.b) / 2 ∧ y.a = (v.a + v.b) / 2 + 1 ∧ y.b = v.b) ∧
    x.xs.length + y.xs.length = v.xs.length ∧ x.old.length + y.old.length ≤ 2 * P.length ∧ swing x.old + swing y.old = swing P

theorem taskT_spec (hX : ∃ X, TaskIs M M' κ top X v) (hP : Splits (fun p => M' p ((v.a + v.b) / 2) - M p ((v.a + v.b) / 2)) v.r v.l P) :
    TurnIs M M' κ top v P (taskT top v P).val ∧
      (taskT top v P).cost ≤ (swing P + swing v.old) * (κ + 1) + 6 * P.length + 2 * v.old.length + 2 * v.xs.length + κ + 10 := by
  have e : taskT top v P = (do
      let s ← moved v P
      let c := v.c + headV P - headV v.old
      let x := (v.a + v.b) / 2
      let o ← v.O.ask s x
      let q := if top then o.2.2 else o.2.1
      if v.xs = [] then return .done []
      else if v.a = v.b then
        let r ← mapL (fun _ => (o.1 + c, q)) v.xs
        return .done r
      else
        let x₁ ← filterL (fun j => decide (j ≤ x)) v.xs
        let x₂ ← filterL (fun j => decide (x < j)) v.xs
        let p₁ ← cutLowT q P
        let p₂ ← cutHighT q P
        return .split ⟨v.O, v.hi, x₁, v.a, x, v.l, q, p₁, s, c⟩ ⟨v.O, v.hi, x₂, x + 1, v.b, q, v.r, p₂, s, c⟩ ()) := by
    simp only [taskT, moved, bind, Nat.add_assoc]
  rw [e]
  clear e
  have key := fun X (h : TaskIs M M' κ top X v) => taskT_move h hP
  obtain ⟨X₀, h₀⟩ := hX
  obtain ⟨k1, k2, k3, -⟩ := key X₀ h₀
  revert key k1 k2 k3
  simp only [val_bind, cost_bind]
  generalize (moved v P) = s
  generalize v.O.ask s.val ((v.a + v.b) / 2) = o
  generalize hq : (if top then o.val.2.2 else o.val.2.1) = q
  generalize hc : v.c + headV P - headV v.old = c
  generalize hx : (v.a + v.b) / 2 = x at hP
  intro key k1 k2 k3
  have hcols := h₀.cols
  by_cases c1 : v.xs = []
  · simp only [ite_eq_left c1, val_pure, cost_pure]
    refine ⟨⟨fun X h => by rw [c1]; exact List.Forall₂.nil, fun A hA => by cases hA; rw [c1]; rfl, fun x y c h => by simp at h⟩, by omega⟩
  by_cases c2 : v.a = v.b
  · simp only [ite_eq_right c1, ite_eq_left c2, val_bind, cost_bind, val_pure, cost_pure, val_mapL, cost_mapL]
    refine ⟨⟨fun X h => ?_, fun A hA => by rw [← Turn.done.inj hA, List.length_map], fun x y c h => by simp at h⟩, by omega⟩
    refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun j hj => ?_)
    have : j = x := by have := h.mem j hj; omega
    rw [this]; exact (key X h).2.2.1
  · simp only [ite_eq_right c1, ite_eq_right c2, val_bind, cost_bind, val_pure, cost_pure, val_filterL, cost_filterL, (cutLowT_spec q P).1, (cutHighT_spec q P).1]
    have t1 := (cutLowT_spec q P).2
    have t2 := (cutHighT_spec q P).2
    have cut := filter_cut x h₀.sorted
    have len := congrArg List.length cut
    rw [List.length_append] at len
    have parts : ∀ X, TaskIs M M' κ top X v →
        TaskIs M M' κ top X (⟨v.O, v.hi, v.xs.filter fun j => decide (j ≤ x), v.a, x, v.l, q, cutLow q P, s.val, c⟩ : Task σ) ∧
          TaskIs M M' κ top X (⟨v.O, v.hi, v.xs.filter fun j => decide (x < j), x + 1, v.b, q, v.r, cutHigh q P, s.val, c⟩ : Task σ) := by
      intro X h
      obtain ⟨-, -, ans, I, w, hO, hw, inside, outside, best⟩ := key X h
      have hr := h.rows
      have hcX := h.cols
      have hw' := h.win x q (by omega) (by omega) ans.2
      have rise := rising_full.1 h.good.old
      refine ⟨⟨h.good, h.hi, by simp only; omega, fun j hj => ?_, h.sorted.filter _, by simp only; omega, fun j z h1 h2 hz => ?_, ?_⟩,
        ⟨h.good, h.hi, by simp only; omega, fun j hj => ?_, h.sorted.filter _, by simp only; omega, fun j z h1 h2 hz => ?_, ?_⟩⟩
      · have := List.mem_filter.1 hj
        have := h.mem j this.1
        simp only [decide_eq_true_eq] at *; omega
      · simp only at h1 h2
        exact ⟨(h.win j z h1 (by omega) hz).1, extreme_up h.good.cols h.good.new h.good.top h2 hz ans.2⟩
      · refine ⟨I, w, _, hO, hw, cutLow_splits (h := v.r) hw'.2 hP, fun p h1 h2 => inside p h1 (h2.trans hw'.2), fun j h1 h2 => ?_⟩
        simp only at h1 h2 ⊢
        refine ⟨(outside j h1 (by omega)).1, fun p h3 h4 => ?_⟩
        have := (best p (by omega) h4).2 h3
        have := rise q p j x (by omega) h3.le h4 (by omega) h2 (by omega)
        omega
      · have := List.mem_filter.1 hj
        have := h.mem j this.1
        simp only [decide_eq_true_eq] at *; omega
      · simp only at h1 h2
        exact ⟨extreme_up h.good.cols h.good.new h.good.top (by omega) ans.2 hz, (h.win j z (by omega) h2 hz).2⟩
      · refine ⟨I, w, _, hO, hw, by have := cutHigh_splits (q := q) hP; rwa [max_eq_right hw'.1] at this, fun p h1 h2 => inside p (hw'.1.trans h1) h2, fun j h1 h2 => ?_⟩
        simp only at h1 h2 ⊢
        refine ⟨fun p h3 h4 => ?_, (outside j (by omega) h2).2⟩
        have := (best p h3 (by omega)).1 h4
        have := rise p q x j h3 h4.le (by omega) (by omega) (by omega) (by omega)
        omega
    refine ⟨⟨fun A A' hA hA' X h => ?_, fun A hA => by simp at hA, fun x' y' c' h => ?_⟩, by omega⟩
    · have := List.rel_append (hA X (parts X h).1) (hA' X (parts X h).2)
      simp only [cut] at this
      exact this
    · obtain ⟨rfl, rfl, -⟩ := Turn.split.inj h
      have := cutLow_length q P
      have := cutHigh_length q P
      obtain ⟨-, -, ans, -⟩ := key X₀ h₀
      have hw' := h₀.win x q (by omega) (by omega) ans.2
      refine ⟨⟨by omega, c1⟩, parts, ⟨rfl, rfl, rfl, rfl, hx.symm, by rw [hx], rfl⟩, len, by simp only; omega, ?_⟩
      have s1 := swing_eq hw'.1 (cutLow_splits (h := v.r) hw'.2 hP)
      have s2 := swing_eq hw'.2 (by have := cutHigh_splits (q := q) hP; rwa [max_eq_right hw'.1] at this)
      simp only [s1, s2, swing_eq (hw'.1.trans hw'.2) hP]
      exact vary_add hw'.1 hw'.2

end RangeLIS.Curve
