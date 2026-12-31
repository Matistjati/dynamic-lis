import RangeLIS.Curve.KSizeLowAct

/-!
# The size of the stored numbers, low crossings 4: events and the run

**Paper:** `sec:formal`, "The size of the numbers".

`say_same`: `Say` does not depend on the choice of the lists.  `event_said`: one event, with the opening after a complete period.  `run_said`: all events until a date.  The proofs follow `event_spec` and `run_spec`, without the prices.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Low
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.PaperText.Below (Ev)

variable {A : Maker} {P : InnerIn} {MM : ℤ} {Y : Spec A} {W : Truth} {I : Ind.Place} {C : Box} {g g' : ℕ} {cut cut' : ℕ → ℤ} {M' : Ind.Num} {u now V S κ₀ K L H c κ D nn : ℕ} {x : Low.Cross A} {O O' : List Low.Begin} {kl kl' : Bool → List (Kid A)} {rs rs' : Bool → ℕ → Script A} {X M : ℤ}

theorem say_same (s : Say P MM X M Y W I C g g' cut cut' u V S κ₀ D x O kl) (h : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O kl rs) (h' : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O' kl' rs') : Say P MM X M Y W I C g g' cut cut' u V S κ₀ D x O' kl' := by
  obtain rfl : O = O' := rep_same h.book.rep h'.book.rep
  obtain rfl : kl = kl' := funext fun b => rep_same (h.rows b).1 (h'.rows b).1
  exact s

/-- A group that has had no opening was told nothing. -/
theorem said_born {r : Script A} {J : Ind.Place} {φ : Fam} {t : ℕ} {q : Lent} {st : A.State} (h : Follows Y W S κ₀ r J φ t q st []) : SaidIn P MM r := fun c hc => by
  refine ⟨fun C V e => ?_, fun L e => absurd e (h.art c hc L)⟩
  have := h.starts
  unfold Script.starts at this
  rw [List.take_length, List.map_eq_nil_iff, List.filter_eq_nil_iff] at this
  exact absurd (by rw [e]; rfl) (this c hc)

/-- What stays the same during a life. -/
structure Calm (P : InnerIn) (MM X M : ℤ) (Y : Spec A) (W : Truth) (I : Ind.Place) (C : Box) (g g' : ℕ) (cut cut' : ℕ → ℤ) (M' : Ind.Num) (u now V S κ₀ K H c κ nn : ℕ) : Prop where
  env : Env Y W I C g g' cut cut' M' u now V S κ₀ K
  hK : 1 ≤ K
  hM : M'.S = S ∧ 1 ≤ S ∧ 1 ≤ M'.save
  hH : 1 ≤ H
  hc : (span I C u).loc W now ≤ c
  hn : W.n ^ 4 ≤ nn ∧ W.n ≤ nn ∧ g ≤ nn ∧ g' ≤ nn
  hn' : c ≤ nn
  kap : openGood.1.unit nn 0 ≤ κ
  cheap : ap nn + tp nn + κ ≤ κ₀
  blocks : BlocksAt X Y W I C g g' cut cut' u S κ₀ now
  above : Above W X
  room : 6 * X ≤ M
  dates : (now : ℤ) ≤ X
  vers : ∀ Vs, VersIn (6 * X) Vs → ∃ m ≤ MM, P.vers m Vs

variable (Q : Calm P MM X M Y W I C g g' cut cut' M' u now V S κ₀ K H c κ nn)
include Q

theorem Calm.opening (h : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O kl rs) (hD : u ≤ D ∧ D ≤ now) (hO : ∀ o ∈ O, o.date < D) (hc : O.length ≤ c) (s : Say P MM X M Y W I C g g' cut cut' u V S κ₀ D x O kl)
    (h' : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D (x.openT D).val O' kl' rs') : Say P MM X M Y W I C g g' cut cut' u V S κ₀ D (x.openT D).val O' kl' :=
  open_said h Q.env Q.hK Q.hM hD hO hc Q.hn Q.hn' Q.kap Q.cheap Q.blocks Q.above Q.room (by have := Q.dates; omega) Q.vers s h'

set_option maxHeartbeats 400000 in
/-- **One event of the span.** -/
theorem event_said (h : Live Y W I C g g' cut cut' u V S κ₀ L H c κ (periodGood.1.unit nn 0) D x O kl rs) (s : Say P MM X M Y W I C g g' cut cut' u V S κ₀ D x O kl) (hD : D + 1 ≤ now) {v : Ev} (hv : (span I C u).own W D (D + 1) = [v])
    (h' : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ (D + 1) (x.eventT (D + 1) v).val O' kl' rs') : Say P MM X M Y W I C g g' cut cut' u V S κ₀ (D + 1) (x.eventT (D + 1) v).val O' kl' := by
  have E := Q.env
  have hs := h.since
  have i := h.inv
  have od := E.order
  have hD' : D + 1 ≤ W.es.length := hD.trans E.dates.2
  obtain ⟨-, vb⟩ := evs_eq hv
  have fc : Low.cuts cut cut' false 0 < v.c.1 ∧ v.c.1 ≤ Low.cuts cut cut' false (ar g g' false) := by
    show cut 0 < v.c.1 ∧ v.c.1 ≤ cut g
    rw [E.cuts.first.1, E.cuts.first.2]; exact ⟨vb.1, vb.2.1⟩
  -- the forward row
  obtain ⟨R₀, r₀, a1, -⟩ := send_spec i E hD' Q.hn' Q.cheap (back := false) Q.hn.2.2.1 (w := v) (fun k _ => own_lane hv _ _) (fun {i m} a b => E.cut_mono a b) fc
  obtain ⟨R₀', a2, a3, a4⟩ := send_said i E hD' Q.hn' Q.cheap (back := false) Q.hn.2.2.1 (w := v) (fun k _ => own_lane hv _ _) (fun {i m} a b => E.cut_mono a b) fc (s.rows false) (s.tidy.1 false)
  obtain rfl : R₀ = R₀' := rep_same a1.1.1 a2
  -- the turned row
  set B : Steps (Table (Kid A)) := if v.c.2 ≤ x.μ then x.sendT true (D + 1) (v.turn x.X x.n) else pure x.bwd with eB
  obtain ⟨R₁, r₁, b1, b3, b4⟩ : ∃ R r, RowAt Y W I C g g' cut cut' u S κ₀ (D + 1) x (O.map Low.Begin.date) true B.val R r ∧ RowSaid P MM Y W I C g g' cut cut' u S κ₀ (D + 1) x (O.map Low.Begin.date) true R ∧ Tidy B.val := by
    by_cases hv2 : v.c.2 ≤ C.c₁
    · have e : B = x.sendT true (D + 1) (v.turn W.X W.n) := by rw [eB, if_pos (by rw [i.ends.2.1]; exact hv2), i.grid.1, i.grid.2]
      rw [e]
      have w1 : ∀ k < ar g g' true, (seat W I C cut cut' u true k).own W D (D + 1) = if Low.cuts cut cut' true k < (v.turn W.X W.n).c.1 ∧ (v.turn W.X W.n).c.1 ≤ Low.cuts cut cut' true (k + 1) then [v.turn W.X W.n] else [] := fun k _ => by
        refine (own_flip hv _ _).trans ?_
        simp only [hv2, true_and]; rfl
      have w2 : Low.cuts cut cut' true 0 < (v.turn W.X W.n).c.1 ∧ (v.turn W.X W.n).c.1 ≤ Low.cuts cut cut' true (ar g g' true) := by
        show cut' 0 < W.X + 1 - v.c.1 ∧ W.X + 1 - v.c.1 ≤ cut' g'
        have := vb.1; have := vb.2.1
        rw [E.cuts.first'.1, E.cuts.first'.2]; omega
      obtain ⟨R, r, q1, -⟩ := send_spec i E hD' Q.hn' Q.cheap (back := true) Q.hn.2.2.2 w1 (fun {i m} a b => E.cut_mono' a b) w2
      obtain ⟨R', q2, q3, q4⟩ := send_said i E hD' Q.hn' Q.cheap (back := true) Q.hn.2.2.2 w1 (fun {i m} a b => E.cut_mono' a b) w2 (s.rows true) (s.tidy.1 true)
      obtain rfl : R = R' := rep_same q1.1.1 q2
      exact ⟨R, r, q1, q3, q4⟩
    · have e : B = pure x.bwd := by rw [eB, if_neg (by rw [i.ends.2.1]; exact hv2)]
      rw [e]
      have w : ∀ k < ar g g' true, (seat W I C cut cut' u true k).own W D (D + 1) = [] := fun k _ => (own_flip hv _ _).trans (by rw [if_neg (fun q => hv2 q.1)])
      exact ⟨_, _, ((i.row true).wait hD' w).1, row_wait (s.rows true) hD' w, s.tidy.1 true⟩
  -- the state after both
  set z : Low.Cross A := { x with fwd := (x.sendT false (D + 1) v).val, bwd := B.val, run := x.run + 1 } with ez
  have iz : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ (D + 1) z O (fun b => if b then R₁ else R₀) (fun b => if b then r₁ else r₀) :=
    ⟨i.grid, i.ends, i.nums, ⟨i.book.rep, i.book.num, i.book.dates⟩, fun back => by cases back; exacts [a1.1, b1.1], fun back k hk => by cases back; exacts [a1.2 k hk, b1.2 k hk], i.pages, fun o ho => ⟨(i.past o ho).1, (i.past o ho).2.trans (Nat.le_succ _)⟩⟩
  have sz : Say P MM X M Y W I C g g' cut cut' u V S κ₀ (D + 1) z O (fun b => if b then R₁ else R₀) :=
    ⟨fun back => by cases back; exacts [a3, b3], ⟨fun back => by cases back; exacts [a4, b4], s.tidy.2⟩, s.pages⟩
  have ey : x.eventT (D + 1) v = (do tick; let F ← x.sendT false (D + 1) v; let B' ← B; let y : Low.Cross A := { x with fwd := F, bwd := B', run := x.run + 1 }; if y.H ≤ y.run then y.openT (D + 1) else return y) := rfl
  have tt := h.total
  by_cases hr : H ≤ x.run + 1
  · have ev : (x.eventT (D + 1) v).val = (z.openT (D + 1)).val := by
      rw [ey]; simp only [val_bind]
      rw [if_pos (show x.H ≤ x.run + 1 by rw [i.nums.2.1]; exact hr)]
    have Oc : O.length ≤ c := by
      have : O.length - 1 ≤ (O.length - 1) * H := Nat.le_mul_of_pos_right _ Q.hH
      have lc : (span I C u).loc W (D + 1) = (span I C u).loc W D + 1 := by rw [Ind.Place.loc_add (I := span I C u) (show u ≤ D from hs) (Nat.le_succ D), hv]; rfl
      have := (Ind.Place.loc_mono (W := W) (I := span I C u) (show u ≤ D + 1 by omega) hD).trans Q.hc
      omega
    rw [ev] at h' ⊢
    exact Q.opening iz ⟨by omega, hD⟩ (fun o ho => Nat.lt_succ_of_le (i.past o ho).2) Oc sz h'
  · have ev : (x.eventT (D + 1) v).val = z := by
      rw [ey]; simp only [val_bind]
      rw [if_neg (show ¬ x.H ≤ x.run + 1 by rw [i.nums.2.1]; exact hr)]; rfl
    rw [ev] at h' ⊢
    exact say_same sz iz h'

/-- **All events until a date.** -/
theorem run_said {D₁ D₂ : ℕ} (h : Live Y W I C g g' cut cut' u V S κ₀ L H c κ (periodGood.1.unit nn 0) D₁ x O kl rs) (s : Say P MM X M Y W I C g g' cut cut' u V S κ₀ D₁ x O kl) (h12 : D₁ ≤ D₂) : D₂ ≤ now → let y := Comp.runT ev₁ ((span I C u).dated W D₁ D₂) x
    ∃ O' kl' rs', Live Y W I C g g' cut cut' u V S κ₀ L H c κ (periodGood.1.unit nn 0) D₂ y.val O' kl' rs' ∧ Say P MM X M Y W I C g g' cut cut' u V S κ₀ D₂ y.val O' kl' := by
  have E := Q.env
  induction D₂, h12 using Nat.le_induction with
  | base =>
    intro _
    rw [Ind.Place.dated_birth]
    exact ⟨O, kl, rs, h, s⟩
  | succ D h12 ih =>
    intro hD
    obtain ⟨O₁, kl₁, rs₁, a1, a2⟩ := ih (by omega)
    have hD' : D + 1 ≤ W.es.length := hD.trans E.dates.2
    have us : u ≤ D := h.since.trans h12
    rw [Ind.Place.dated_succ _ h12]
    obtain ⟨p1, -⟩ := runT_append (ev₁ (A := A)) ((span I C u).dated W D₁ D) (((span I C u).own W D (D + 1)).map fun v => (D + 1, v)) x
    set y := Comp.runT ev₁ ((span I C u).dated W D₁ D) x with ey
    have one : ((span I C u).own W D (D + 1)).length ≤ 1 := (List.length_filter_le _ _).trans evs_one
    rcases e : (span I C u).own W D (D + 1) with _ | ⟨v, _ | ⟨w, L'⟩⟩
    rotate_right
    · rw [e] at one; simp at one
    · obtain ⟨rs₂, b1, -⟩ := a1.wait E hD' e
      rw [e] at p1
      have n1 : ∀ k < g, (lane I C u (cut k) (cut (k + 1))).own W D (D + 1) = [] := fun k hk => by
        refine List.length_eq_zero_iff.1 (Nat.le_zero.1 ?_)
        have : (lane I C u (cut k) (cut (k + 1))).In (span I C u) := ⟨rfl, ⟨by show I.a ≤ cut k; rw [← E.cuts.first.1]; exact E.cut_mono (Nat.zero_le k) hk.le, by show cut (k + 1) ≤ I.b; rw [← E.cuts.first.2]; exact E.cut_mono (show k + 1 ≤ g from hk) le_rfl⟩, ⟨le_rfl, le_rfl⟩, le_rfl⟩
        have := Ind.Place.own_le (W := W) (u := D) (t := D + 1) this
        rw [e] at this; exact this
      have n2 : ∀ k < g', (Low.flip W I C u (cut' k) (cut' (k + 1))).own W D (D + 1) = [] := fun k hk => by
        refine List.length_eq_zero_iff.1 (Nat.le_zero.1 ?_)
        have := flip_own (W := W) (I := I) (C := C) (u := u) (v := D) (s := D + 1) E.cuts E.order.2 (E.cut_mono' (Nat.zero_le k) hk.le) (E.cut_mono' (show k + 1 ≤ g' from hk) le_rfl)
        rw [e] at this; exact this
      have p1' : (Comp.runT ev₁ ((span I C u).dated W D₁ D ++ List.map (fun v => (D + 1, v)) []) x).val = y.val := p1
      refine ⟨O₁, kl₁, rs₂, by rw [p1']; exact b1, by rw [p1']; exact ⟨fun back => row_wait (a2.rows back) hD' (by cases back; exacts [n1, n2]), a2.tidy, a2.pages⟩⟩
    · have hl : (span I C u).loc W (D + 1) ≤ c := (Ind.Place.loc_mono (I := span I C u) (us.trans (Nat.le_succ D)) hD).trans Q.hc
      obtain ⟨O₂, kl₂, rs₂, b1, -, -⟩ := event_spec a1 E Q.hK Q.hM hD Q.hH hl Q.hn Q.hn' Q.kap Q.cheap e
      rw [e] at p1
      have p1' : (Comp.runT ev₁ ((span I C u).dated W D₁ D ++ List.map (fun v => (D + 1, v)) [v]) x).val = (y.val.eventT (D + 1) v).val := p1
      exact ⟨O₂, kl₂, rs₂, by rw [p1']; exact b1, by rw [p1']; exact event_said Q a1 a2 hD e b1.inv⟩

end RangeLIS.Curve.Size
