module

public import RangeLIS.BelowHalf.LiveRows

/-!
# Part 5: the changed maxima (`hit`, `spot`, `changed` of `LiveDefs.lean`)

`Raise`: the event leads from the lower state `(b, M)` to the higher one `(b', M')`, and its readers are right. If the old version is the lower one, an argument with
a changed maximum is found by `spot`, and all by `hit` around it; if it is the higher one, the extreme winners decide (`gain_ends` of `MeetGain.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Dual

open Steps Store
open Meet
open DynLIS.CubeOuter (Price lg)

variable {B : Base} {n κ K : ℕ} {S : Shape} {M M' : Mat} {b b' G G' g g' u u' p q p' q' α β : ℤ → ℤ} {E : Event} {A R : ℤ → ℤ → Prop} {V : Roots}
  {m : ℤ → ℤ → Steps ℤ}

/-- From the lower to the higher state. `A`: the changed entries of the matrix, `R`: those of `b + M`. -/
structure Raise (E : Event) (κ : ℕ) (S : Shape) (A : ℤ → ℤ → Prop) (α β b : ℤ → ℤ) (M : Mat) (b' : ℤ → ℤ) (M' : Mat) (R : ℤ → ℤ → Prop) : Prop where
  edit : Edit S M M' A
  marks : Marks E κ S A α β
  raised : Raised S b M b' M' R
  cols : ∀ x, S.Col x → (∀ z, S.Feas z x → (R z x ↔ (E.cols x).val.1 ≤ z ∧ z < (E.cols x).val.2)) ∧ (E.cols x).cost ≤ κ
  cols_down : ∀ x y, S.Col x → S.Col y → x ≤ y → (E.cols y).val.1 ≤ (E.cols x).val.1 ∧ (E.cols y).val.2 ≤ (E.cols x).val.2
  weight : ∀ w, E.wt = some w → ∀ z x, R z x ↔ w.1 ≤ z ∧ z ≤ w.2
  matrix : E.wt = none → ∀ z x, R z x ↔ A z x

theorem hit_spec (F : Fr B n κ S) (H : At B S κ K V M b G g u p q m) (D : Raise E κ S A α β b M b' M' R) (hG' : Top S b' M' G') {x : ℤ}
    (hx : S.Col x) : ((hit B m V E x).val = true ↔ G' x = G x + 1) ∧ (hit B m V E x).cost ≤ two n (rowC n κ K) + κ + K := by
  obtain ⟨t1, ⟨t2, t3⟩, t4⟩ := tied_spec F H.rising (H.rows F) x
  obtain ⟨c1, c2⟩ := D.cols x hx
  have t5 : (tied B (ends B m V) x).cost ≤ two n (rowC n κ K) := t4
  obtain ⟨⟨f1, f2⟩, -⟩ := H.zero (max (tied B (ends B m V) x).val.1 (E.cols x).val.1) (min (tied B (ends B m V) x).val.2 ((E.cols x).val.2 - 1))
    (t2.trans (le_max_left _ _)) ((min_le_left _ _).trans t3)
  have nn := fun i (h1 : max (tied B (ends B m V) x).val.1 (E.cols x).val.1 ≤ i) (h2 : i ≤ min (tied B (ends B m V) x).val.2 ((E.cols x).val.2 - 1)) =>
    H.gap_nonneg (z := i) (F.row.2 ⟨by omega, by omega⟩)
  simp only [hit, val_bind, val_pure, cost_bind, cost_pure]
  refine ⟨?_, by omega⟩
  rw [Option.isSome_iff_ne_none, ne_eq, (f1.zero nn).2, hit_iff F.good D.raised H.top hG' hx]
  constructor
  · intro h
    push Not at h
    obtain ⟨z, h1, h2, h3⟩ := h
    have hz : S.Row z := F.row.2 ⟨by omega, by omega⟩
    have hs := (t1 z hz).2 ⟨by omega, by omega⟩
    exact ⟨z, hs, by have := H.gap z x hs; omega, (c1 z hs.1).2 ⟨by omega, by omega⟩⟩
  · rintro ⟨z, hs, h1, h2⟩ h
    have := (t1 z hs.1.1).1 hs
    have := (c1 z hs.1).1 h2
    exact h z (by omega) (by omega) (by have := H.gap z x hs; omega)

/-- The cost of `spot`. -/
def spotC (n κ K : ℕ) : ℕ := two n (rowC n κ K + κ) + κ + 2 * K + rowC n κ K + κ

theorem spot_spec (F : Fr B n κ S) (H : At B S κ K V M b G g u p q m) (D : Raise E κ S A α β b M b' M' R) (hM' : Rising S M') (hG' : Top S b' M' G') :
    (∀ x, (spot B m V E).val = some x → S.Col x ∧ G' x = G x + 1) ∧ ((spot B m V E).val = none → ∀ x, S.Col x → G' x ≠ G x + 1) ∧
      (spot B m V E).cost ≤ spotC n κ K := by
  unfold spotC
  rcases e : E.wt with _ | w
  · have hR := D.matrix e
    obtain ⟨b1, b2, b3⟩ := meets_spec F H.rising hM' D.edit (H.rows F) D.marks B.x0 B.x1
    obtain ⟨⟨f1, f2⟩, -⟩ := H.zero (max B.lo (meets B (ends B m V) E B.x0 B.x1).val.1) (min B.hi (meets B (ends B m V) E B.x0 B.x1).val.2)
      (le_max_left _ _) (min_le_left _ _)
    have b4 : (meets B (ends B m V) E B.x0 B.x1).cost ≤ two n (rowC n κ K + κ) + κ := b3
    have nn := fun i (h1 : max B.lo (meets B (ends B m V) E B.x0 B.x1).val.1 ≤ i) (h2 : i ≤ min B.hi (meets B (ends B m V) E B.x0 B.x1).val.2) =>
      H.gap_nonneg (z := i) (F.row.2 ⟨by omega, by omega⟩)
    obtain ⟨g1, g2⟩ := f1.zero nn
    simp only [spot, e, val_bind, cost_bind]
    rcases o : (V.z.firstLe B.z (max B.lo (meets B (ends B m V) E B.x0 B.x1).val.1) (min B.hi (meets B (ends B m V) E B.x0 B.x1).val.2) 0).val with _ | z
    · simp only [val_pure, cost_pure]
      refine ⟨by simp, fun _ x hx h => ?_, by omega⟩
      obtain ⟨z, hs, h1, h2⟩ := (hit_iff F.good D.raised H.top hG' hx).1 h
      have rx := F.col.1 hx
      have := (b1 z hs.1.1).1 ⟨x, hs, (hR z x).1 h2, rx.1, by omega⟩
      have := F.row.1 hs.1.1
      exact g2.1 o z (by omega) (by omega) (by have := H.gap z x hs; omega)
    · obtain ⟨⟨h1, h2, h3⟩, -⟩ := g1 z (by rw [o]; rfl)
      have hz : S.Row z := F.row.2 ⟨by omega, by omega⟩
      obtain ⟨i1, i2⟩ := (H.rows F).read z hz
      obtain ⟨j1, j2⟩ := D.marks.rows z hz
      have i3 : (ends B m V z).cost ≤ rowC n κ K := i2
      simp only [val_bind, val_pure, cost_bind, cost_pure, i1, j1]
      refine ⟨fun x hx => ?_, by simp, by omega⟩
      obtain rfl := Option.some.inj hx
      obtain ⟨y, hs, ay, -⟩ := (b1 z hz).2 ⟨by omega, by omega⟩
      have s1 := (H.ends z hz y).1 hs
      have s2 := (D.marks.ends.mem z hz y).1 ay
      have hs' : Sits S M G z (max (p z) (α z)) := (H.ends z hz _).2 ⟨le_max_left _ _, by omega⟩
      have ha : A z (max (p z) (α z)) := (D.marks.ends.mem z hz _).2 ⟨le_max_right _ _, by omega⟩
      have hc := F.good.first hs'.1
      exact ⟨hc, (hit_iff F.good D.raised H.top hG' hc).2 ⟨z, hs', by have := H.gap z _ hs'; omega, (hR _ _).2 ha⟩⟩
  · have hR := D.weight w e
    obtain ⟨⟨f1, f2⟩, -⟩ := H.zero (max B.lo w.1) (min B.hi w.2) (le_max_left _ _) (min_le_left _ _)
    obtain ⟨g1, g2⟩ := f1.zero fun i h1 h2 => H.gap_nonneg (z := i) (F.row.2 ⟨by omega, by omega⟩)
    simp only [spot, e, val_bind, cost_bind]
    rcases o : (V.z.firstLe B.z (max B.lo w.1) (min B.hi w.2) 0).val with _ | z
    · simp only [val_pure, cost_pure]
      refine ⟨by simp, fun _ x hx h => ?_, by omega⟩
      obtain ⟨z, hs, h1, h2⟩ := (hit_iff F.good D.raised H.top hG' hx).1 h
      have := (hR z x).1 h2
      have := F.row.1 hs.1.1
      exact g2.1 o z (by omega) (by omega) (by have := H.gap z x hs; omega)
    · obtain ⟨⟨h1, h2, h3⟩, -⟩ := g1 z (by rw [o]; rfl)
      have hz : S.Row z := F.row.2 ⟨by omega, by omega⟩
      obtain ⟨i1, i2⟩ := H.wit z hz
      simp only [val_bind, val_pure, cost_bind, cost_pure, i1]
      refine ⟨fun x hx => ?_, by simp, by omega⟩
      obtain rfl := Option.some.inj hx
      have hs := H.sit z hz
      have hc := F.good.first hs.1
      exact ⟨hc, (hit_iff F.good D.raised H.top hG' hc).2 ⟨z, hs, by have := H.gap z _ hs; omega, (hR _ _).2 ⟨by omega, by omega⟩⟩⟩

/-- The cost of `changed`. -/
def changedC (n κ K : ℕ) : ℕ := spotC n κ K + two n (two n (rowC n κ K) + κ + K) + two n (3 * K + two n (rowC n κ K) + κ)

/-- **The changed maxima, from the lower state.** -/
theorem changed_low (F : Fr B n κ S) (H : At B S κ K V M b G g u p q m) (D : Raise E κ S A α β b M b' M' R) (hM' : Rising S M')
    (hG' : Top S b' M' G') (conv : ∃ l r, Grows S G G' fun x => l ≤ x ∧ x < r) (up : E.up = true) : let J := changed B m V E;
    (∀ x, S.Col x → (G' x = G x + 1 ↔ J.val.1 ≤ x ∧ x ≤ J.val.2)) ∧ (J.val.1 ≤ J.val.2 → B.x0 ≤ J.val.1 ∧ J.val.2 ≤ B.x1) ∧ J.cost ≤ changedC n κ K := by
  obtain ⟨s1, s2, s3⟩ := spot_spec F H D hM' hG'
  obtain ⟨l, r, hJ⟩ := conv
  simp only [changed, up, ↓reduceIte, val_bind, cost_bind]
  unfold changedC
  rcases o : (spot B m V E).val with _ | x
  · simp only [val_pure, cost_pure]
    exact ⟨fun x hx => ⟨fun h => absurd h (s2 o x hx), fun h => by omega⟩, fun h => by omega, by omega⟩
  · obtain ⟨hx, hg⟩ := s1 x o
    have rx := F.col.1 hx
    have ch := fun y (hy : S.Col y) => (hit_spec F H D hG' hy).1
    have inJ : ∀ y, S.Col y → (G' y = G y + 1 ↔ l ≤ y ∧ y < r) := fun y hy => by
      have := hJ y hy
      by_cases h : l ≤ y ∧ y < r
      · exact iff_of_true (this.1 h) h
      · exact iff_of_false (by rw [this.2 h]; omega) h
    have key := fun y h1 h2 => around_spec (i := y) rx.1 rx.2 ((ch x hx).2 hg) (fun i j k h1 h2 h3 h4 h5 h6 => by
      have ci : S.Col i := F.col.2 ⟨h1, by omega⟩
      have cj : S.Col j := F.col.2 ⟨by omega, by omega⟩
      have ck : S.Col k := F.col.2 ⟨by omega, h4⟩
      have a1 := (inJ i ci).1 ((ch i ci).1 h5)
      have a2 := (inJ k ck).1 ((ch k ck).1 h6)
      exact (ch j cj).2 ((inJ j cj).2 ⟨by omega, by omega⟩)) h1 h2
    refine ⟨fun y hy => ?_, fun _ => ?_, ?_⟩
    · rw [← ch y hy]; exact key y (F.col.1 hy).1 (F.col.1 hy).2
    · exact ⟨(DynLIS.CubeBlock.K3.first_range _ (by omega)).1, (DynLIS.CubeBlock.K3.last_range _ (by omega)).2⟩
    · have := around_cost F.args rx.1 rx.2 fun i h1 h2 => (hit_spec F H D hG' (F.col.2 ⟨h1, h2⟩)).2
      have : (around B.x0 B.x1 x (hit B m V E)).cost ≤ two n (two n (rowC n κ K) + κ + K) := this
      simp only; omega

/-- **The changed maxima, from the higher state.** -/
theorem changed_high (F : Fr B n κ S) (H : At B S κ K V M' b' G' g u p q m) (D : Raise E κ S A α β b M b' M' R) (hG : Top S b M G)
    (up : E.up = false) : let J := changed B m V E;
    (∀ x, S.Col x → (G' x = G x + 1 ↔ J.val.1 ≤ x ∧ x ≤ J.val.2)) ∧ (J.val.1 ≤ J.val.2 → B.x0 ≤ J.val.1 ∧ J.val.2 ≤ B.x1) ∧ J.cost ≤ changedC n κ K := by
  have h0 : B.x0 ≤ B.x1 + 1 := by
    have := F.from_x0 (z := B.lo) (F.row.2 ⟨le_rfl, F.some⟩)
    have := F.good.full B.lo (F.row.2 ⟨le_rfl, F.some⟩)
    rw [F.stop_eq] at this; omega
  have ak := fun x hx => ask_spec F H (x := x) hx
  have u1 : DynLIS.CubeBlock.K3.Up B.x0 B.x1 fun j => do
      let w ← (do let r ← ask B m V j; return r.2 : Steps (ℤ × ℤ)); let e ← E.cols j; return decide (e.1 ≤ w.1) := fun i j h1 h2 h3 h => by
    have ci : S.Col i := F.col.2 ⟨h1, by omega⟩
    have cj : S.Col j := F.col.2 ⟨by omega, h3⟩
    simp only [val_bind, val_pure, decide_eq_true_eq] at h ⊢
    exact (D.cols_down i j ci cj h2).1.trans (h.trans (least_up F.good H.rising H.top h2 (ak i ci).2.1 (ak j cj).2.1))
  have u2 : DynLIS.CubeBlock.K3.Down B.x0 B.x1 fun j => do
      let w ← (do let r ← ask B m V j; return r.2 : Steps (ℤ × ℤ)); let e ← E.cols j; return decide (w.2 < e.2) := fun i j h1 h2 h3 h => by
    have ci : S.Col i := F.col.2 ⟨h1, by omega⟩
    have cj : S.Col j := F.col.2 ⟨by omega, h3⟩
    simp only [val_bind, val_pure, decide_eq_true_eq] at h ⊢
    exact (greatest_up F.good H.rising H.top h2 (ak i ci).2.2.1 (ak j cj).2.2.1).trans_lt (h.trans_le (D.cols_down i j ci cj h2).2)
  simp only [changed, up, Bool.false_eq_true, ↓reduceIte, gains]
  refine ⟨fun x hx => ?_, fun _ => ⟨(DynLIS.CubeBlock.K3.first_range _ h0).1, (DynLIS.CubeBlock.K3.last_range _ h0).2⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := F.col.1 hx
    rw [← both_spec u1 u2 h1 h2, gain_ends F.good D.raised hG H.top hx (D.cols x hx).1 (ak x hx).2.1 (ak x hx).2.2.1]
    simp only [val_bind, val_pure, decide_eq_true_eq]
  · have c := both_cost (n := n) (κ := 3 * K + two n (rowC n κ K) + κ) (p := fun j => do
      let w ← (do let r ← ask B m V j; return r.2 : Steps (ℤ × ℤ)); let e ← E.cols j; return decide (e.1 ≤ w.1)) (q := fun j => do
      let w ← (do let r ← ask B m V j; return r.2 : Steps (ℤ × ℤ)); let e ← E.cols j; return decide (w.2 < e.2)) F.args fun i h1 h2 => by
        have := (ak i (F.col.2 ⟨h1, h2⟩)).2.2.2
        have := (D.cols i (F.col.2 ⟨h1, h2⟩)).2
        simp only [cost_bind, cost_pure]; omega
    have c' : _ ≤ two n (3 * K + two n (rowC n κ K) + κ) := c
    unfold changedC
    exact c'.trans (Nat.le_add_left _ _)

end RangeLIS.BelowHalf.Dual
