import RangeLIS.Curve.OCrossDefs

/-!
# One low crossing in the true history: the geometry at two dates

**Paper:** `lem:low-step`.

`Low.at_ W I C g cut v s`: the low crossing `C` of the slab of `I` between the dates `v ≤ s` of the file, as the object `Low` of O1–O4.
Its raw transfers are the scores of the groups: of the forward ones directly, of the turned ones after the move by `δ = n - μ` (`back_raw`); its events are those of the span.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open RangeLIS.Curve.Ind
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.PaperText.Below (Ev OneEach OkRun ptsAt evsAt turnPt turnV turn ch tr runEv turn_turn turn_run ch_turn ptsAt_run)

section grid

variable {X n : ℕ} {P : Finset PaperText.Below.Pt} {es : List Ev} {g : Bool} {u t D : ℕ}

theorem ptsAt_not : ptsAt X n P es (!g) D = turn X n (ptsAt X n P es g D) := by
  cases g
  · simp [ptsAt]
  · simp [ptsAt, turn_turn]

theorem turnE_turnE {X n : ℤ} (e : Ev) : (e.turn X n).turn X n = e := by
  unfold Ev.turn; simp only [PaperText.Below.turnPt_turnPt]

theorem evsAt_not : evsAt X n es (!g) u t = (evsAt X n es g u t).map (Ev.turn X n) := by
  cases g
  · simp [evsAt]
  · simp only [evsAt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_map]
    exact (List.map_id'' (fun e => turnE_turnE e) _).symm

/-- The turned grid, seen from `μ`. -/
theorem tr_local {X n μ : ℤ} (Q : Finset PaperText.Below.Pt) (x₀ x₁ x j : ℤ) : tr (turn X n Q) x₀ x₁ (x + (n - μ)) (j + (n - μ)) = tr (turn 0 μ Q) (x₀ - X) (x₁ - X) x j := by
  have h1 := ch_turn (X := X) (n := n) Q (X - x₁, μ - j) (X - x₀, μ - x)
  have h2 := ch_turn (X := 0) (n := μ) Q (X - x₁, μ - j) (X - x₀, μ - x)
  unfold tr
  rw [← h2] at h1
  unfold turnV at h1
  simp only at h1
  convert h1 using 3 <;> ring

end grid

/-- The crossing as a place of its own: the slab of `I`, the labels `r₁ … c₂`. -/
def span (I : Ind.Place) (C : Box) (u : ℕ) : Ind.Place := ⟨I.g, I.a, I.b, C.r₁, C.c₂, u⟩

/-- **The crossing between two dates.** -/
def at_ (W : Truth) (I : Ind.Place) (C : Box) (g : ℕ) (cut : ℕ → ℤ) (v s : ℕ) : Low := ⟨g, cut, C.r₁, C.c₁, C.c₂, I.file W v, evsAt W.X W.n W.es I.g v s⟩

/-- The date that a Boolean means. -/
def day (v s : ℕ) (d : Bool) : ℕ := if d then s else v

/-- The place of a turned group in local coordinates. -/
def flip (W : Truth) (I : Ind.Place) (C : Box) (u : ℕ) (a b : ℤ) : Ind.Place := ⟨!I.g, a, b, W.n - C.c₁, W.n - C.r₁, u⟩

/-- The place of a forward group. -/
def lane (I : Ind.Place) (C : Box) (u : ℕ) (a b : ℤ) : Ind.Place := ⟨I.g, a, b, C.r₁, C.c₂, u⟩

/-- Cuts of both rows. -/
structure Cuts (W : Truth) (I : Ind.Place) (g g' : ℕ) (cut cut' : ℕ → ℤ) : Prop where
  first : cut 0 = I.a ∧ cut g = I.b
  mono : ∀ k < g, cut k ≤ cut (k + 1)
  first' : cut' 0 = W.X - I.b ∧ cut' g' = W.X - I.a
  mono' : ∀ k < g', cut' k ≤ cut' (k + 1)

variable {W : Truth} {I : Ind.Place} {C : Box} {g g' : ℕ} {cut cut' : ℕ → ℤ} {u v s t : ℕ} {d : Bool}

theorem file_run (h1 : OneEach W.P) (h2 : OkRun W.P W.es) (h : v ≤ s) : OneEach (I.file W v) ∧ OkRun (I.file W v) (evsAt W.X W.n W.es I.g v s) ∧ I.file W s = runEv (I.file W v) (evsAt W.X W.n W.es I.g v s) := ptsAt_run h2 h1 I.g h

theorem at_pts (h1 : OneEach W.P) (h2 : OkRun W.P W.es) (h : v ≤ s) : (at_ W I C g cut v s).pts d = I.file W (day v s d) := by
  cases d
  · rfl
  · exact (file_run h1 h2 h).2.2.symm

theorem at_ok (h1 : OneEach W.P) (h2 : OkRun W.P W.es) (h : v ≤ s) (hc : Cuts W I g g' cut cut') (ho : C.r₁ < C.c₁ ∧ C.c₁ ≤ C.c₂) : (at_ W I C g cut v s).Ok :=
  ⟨(file_run h1 h2 h).1, (file_run h1 h2 h).2.1, hc.mono, ho⟩

theorem at_T (h1 : OneEach W.P) (h2 : OkRun W.P W.es) (h : v ≤ s) (hc : Cuts W I g g' cut cut') : (at_ W I C g cut v s).T d = I.score W (day v s d) := by
  unfold Low.T; rw [at_pts h1 h2 h]
  show slab (I.file W (day v s d)) (cut 0) (cut g) = _
  rw [hc.first.1, hc.first.2]; rfl

theorem at_raw (h1 : OneEach W.P) (h2 : OkRun W.P W.es) (h : v ≤ s) (k : ℕ) : (at_ W I C g cut v s).row.M k d = (lane I C u (cut k) (cut (k + 1))).score W (day v s d) := by
  show slab ((at_ W I C g cut v s).pts d) (cut k) (cut (k + 1)) = _
  rw [at_pts h1 h2 h]; rfl

/-- The cuts of the turned row in local coordinates. -/
def local_ (W : Truth) (cut' : ℕ → ℤ) (k : ℕ) : ℤ := cut' k - W.X

theorem at_turned (hc : Cuts W I g g' cut cut') : Turned (at_ W I C g cut v s) g' (local_ W cut') where
  first := by show cut' 0 - W.X = -cut g; rw [hc.first'.1, hc.first.2]; ring
  last := by show cut' g' - W.X = -cut 0; rw [hc.first'.2, hc.first.1]; ring
  cuts k hk := by have := hc.mono' k hk; unfold local_; omega

/-- **The number of events is the number of events of the span.** -/
theorem at_count (hc : Cuts W I g g' cut cut') : (at_ W I C g cut v s).count = ((span I C u).own W v s).length := by
  unfold Low.count Ind.Place.own
  rw [List.countP_eq_length_filter]
  show (List.filter (fun e => decide (Ev.InBox (cut 0) (cut g) C.r₁ C.c₂ e)) _).length = _
  rw [hc.first.1, hc.first.2]; rfl

/-- **The raw transfers of the turned row** are the scores of the turned groups, moved by `δ = n - μ`. -/
theorem back_raw (h1 : OneEach W.P) (h2 : OkRun W.P W.es) (h : v ≤ s) (k : ℕ) (x j : ℤ) :
    ((at_ W I C g cut v s).back g' (local_ W cut')).row.M k d x j = (flip W I C u (cut' k) (cut' (k + 1))).score W (day v s d) (x + (W.n - C.c₁)) (j + (W.n - C.c₁)) := by
  show (tr (((at_ W I C g cut v s).back g' (local_ W cut')).pts d) (cut' k - W.X) (cut' (k + 1) - W.X) x j : ℤ) = tr (ptsAt W.X W.n W.P W.es (!I.g) (day v s d)) (cut' k) (cut' (k + 1)) _ _
  rw [back_pts, at_pts h1 h2 h, ptsAt_not, tr_local]; rfl

/-- An event of the turned row is an event of the span with a height up to `μ`. -/
theorem back_count (hc : Cuts W I g g' cut cut') : backCount (at_ W I C g cut v s) g' (local_ W cut') = ((flip W I C u (cut' 0) (cut' g')).own W v s).length := by
  unfold backCount Src.count Ind.Place.own
  rw [List.countP_eq_length_filter]
  show (List.filter _ ((evsAt W.X W.n W.es I.g v s).map (Ev.turn 0 C.c₁))).length = (List.filter _ (evsAt W.X W.n W.es (!I.g) v s)).length
  rw [evsAt_not, List.filter_map, List.filter_map, List.length_map, List.length_map]
  congr 1
  refine List.filter_congr fun e _ => ?_
  rw [Function.comp, Function.comp, decide_eq_decide]
  show (cut' 0 - W.X < 0 + 1 - e.c.1 ∧ 0 + 1 - e.c.1 ≤ cut' g' - W.X ∧ (0 : ℤ) < C.c₁ + 1 - e.c.2 ∧ C.c₁ + 1 - e.c.2 ≤ C.c₁ - C.r₁) ↔ (cut' 0 < W.X + 1 - e.c.1 ∧ W.X + 1 - e.c.1 ≤ cut' g' ∧ (W.n - C.c₁ : ℤ) < W.n + 1 - e.c.2 ∧ W.n + 1 - e.c.2 ≤ W.n - C.r₁)
  omega

/-- The turned slab sees no more events than the span. -/
theorem flip_own (hc : Cuts W I g g' cut cut') (ho : C.c₁ ≤ C.c₂) {a b : ℤ} (ha : cut' 0 ≤ a) (hb : b ≤ cut' g') : ((flip W I C u a b).own W v s).length ≤ ((span I C u).own W v s).length := by
  unfold Ind.Place.own
  show (List.filter _ (evsAt W.X W.n W.es (!I.g) v s)).length ≤ (List.filter _ (evsAt W.X W.n W.es I.g v s)).length
  rw [evsAt_not, List.filter_map, List.length_map]
  refine (List.monotone_filter_right _ fun e he => ?_).length_le
  rw [Function.comp, decide_eq_true_eq] at he
  rw [decide_eq_true_eq]
  have he : a < W.X + 1 - e.c.1 ∧ W.X + 1 - e.c.1 ≤ b ∧ (W.n - C.c₁ : ℤ) < W.n + 1 - e.c.2 ∧ W.n + 1 - e.c.2 ≤ W.n - C.r₁ := he
  show I.a < e.c.1 ∧ e.c.1 ≤ I.b ∧ C.r₁ < e.c.2 ∧ e.c.2 ≤ C.c₂
  have := hc.first'
  omega

end RangeLIS.Curve.Low
