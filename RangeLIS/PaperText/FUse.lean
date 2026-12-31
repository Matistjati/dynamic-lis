import RangeLIS.PaperText.FHistoryMain
import RangeLIS.PaperText.FReplayMain

/-!
# The conditions hold where the lemmas are used

Lemma "All pairs" speaks of all high rectangles that are *in use*: at most `V` events in the slab and the range since
the birth.  Lemmas "Routes" and "Replay" need that the pieces of the routes are good "at all dates".  Here: the second
follows from the first, for routes and low rectangles that begin at any date of the history, in the grid and in the
turned grid.
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {Q : ℕ} {χ : Fin Q → ℕ} {P : Finset Pt} {es : List Ev} {X n : ℕ}

/-- The events of the list with a point in the slab `(a,b]` and a height in `(x,z]`. -/
def inBox (a b x z : ℤ) (q : List Ev) : ℕ := (q.filter fun e => decide (e.InBox a b x z)).length

/-- In the history `es` from the points `P` on, all high rectangles are good while they are in use.  The birth is after
the events `p`, the present date after the events `p ++ q`. -/
def GoodHist (χ : Fin Q → ℕ) (X n : ℕ) (P : Finset Pt) (es : List Ev) : Prop :=
  ∀ p q r, es = p ++ q ++ r → ∀ (a b xm xp : ℤ) (Pm V : ℕ), 0 ≤ a → a ≤ b → b ≤ X → 0 ≤ xm → xm ≤ xp → xp ≤ n →
    1 ≤ V → inBox a b xm xp q ≤ V → ∀ η ∈ terms (runEv P p) a b Pm V xm xp,
      η.Good (runEv P p) a b V χ (runEv P (p ++ q))

/-- The event of Lemma "All pairs" gives `GoodHist` in both grids. -/
theorem goodHist_of_use (h : ∀ u : InUse, u.Ok X n P es → u.Good X n P es χ) :
    GoodHist χ X n P es ∧ GoodHist χ X n (turn X n P) (es.map (Ev.turn X n)) := by
  have cut : ∀ p q r : List Ev, es = p ++ q ++ r → es.take p.length = p ∧ es.take (p ++ q).length = p ++ q ∧
      (es.take (p ++ q).length).drop p.length = q ∧ p.length ≤ (p ++ q).length ∧ (p ++ q).length ≤ es.length := by
    rintro p q r rfl
    have t : (p ++ q ++ r).take (p ++ q).length = p ++ q := List.take_left
    exact ⟨by rw [List.append_assoc]; exact List.take_left, t, by rw [t]; exact List.drop_left, by simp, by simp⟩
  constructor
  · intro p q r he a b xm xp Pm V h1 h2 h3 h4 h5 h6 h7 h8 η hη hh
    obtain ⟨c1, c2, c3, c4, c5⟩ := cut p q r he
    have e0 : ptsAt X n P es false p.length = runEv P p := by simp only [ptsAt, Bool.false_eq_true, ite_false, c1]
    have e1 : ptsAt X n P es false (p ++ q).length = runEv P (p ++ q) := by
      simp only [ptsAt, Bool.false_eq_true, ite_false, c2]
    have := h ⟨false, p.length, (p ++ q).length, a, b, xm, xp, Pm, V, η⟩
      ⟨⟨c4, c5⟩, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, by rw [e0]; exact hη, hh, by
        simp only [evsAt, Bool.false_eq_true, ite_false, c3]; exact h8⟩
    unfold InUse.Good at this
    simp only [e0, e1] at this
    exact this hh
  · intro p q r he a b xm xp Pm V h1 h2 h3 h4 h5 h6 h7 h8 η hη hh
    obtain ⟨pq, r', e', k1, k2⟩ := List.map_eq_append_iff.1 he
    obtain ⟨p', q', e'', k3, k4⟩ := List.map_eq_append_iff.1 k1
    subst e''
    obtain ⟨c1, c2, c3, c4, c5⟩ := cut p' q' r' e'
    have e0 : ptsAt X n P es true p'.length = runEv (turn X n P) p := by
      simp only [ptsAt, ite_true, c1]; rw [turn_run, k3]
    have e1 : ptsAt X n P es true (p' ++ q').length = runEv (turn X n P) (p ++ q) := by
      simp only [ptsAt, ite_true, c2]; rw [turn_run, List.map_append, k3, k4]
    have := h ⟨true, p'.length, (p' ++ q').length, a, b, xm, xp, Pm, V, η⟩
      ⟨⟨c4, c5⟩, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, by rw [e0]; exact hη, hh, by
        simp only [evsAt, ite_true, c3]; rw [k4]; exact h8⟩
    unfold InUse.Good at this
    simp only [e0, e1] at this
    exact this hh

/-! ### Routes -/

namespace RouteData
variable {r : ℕ} {D : RouteData r}

/-- Every present copy of a piece was born at a date of the history, and `age` counts the events in it since then. -/
def BirthOk (D : RouteData r) (P : Finset Pt) (pre : List Ev) (st : RouteSt r) : Prop := ∀ L : ℤ × ℤ, ∃ p q,
  pre = p ++ q ∧ st.birth L = runEv P p ∧ inBox L.1 L.2 D.xm D.xp q = st.age L ∧ st.age L < D.S

theorem inBox_append (a b x z : ℤ) (q : List Ev) (e : Ev) :
    inBox a b x z (q ++ [e]) = inBox a b x z q + if e.InBox a b x z then 1 else 0 := by
  unfold inBox
  rw [List.filter_append, List.length_append]
  congr 1
  split_ifs with h <;> simp [h]

theorem start_birth (hD : D.Ok) (pre : List Ev) : D.BirthOk P pre (D.start (runEv P pre)) :=
  fun _ => ⟨pre, [], by simp, rfl, rfl, hD.size⟩

theorem step_birth (hD : D.Ok) {pre : List Ev} {st : RouteSt r} {e : Ev} (h : D.BirthOk P pre st)
    (hP : st.P = runEv P pre) : D.BirthOk P (pre ++ [e]) (D.step χ st e) := by
  intro L
  obtain ⟨p, q, h1, h2, h3, h4⟩ := h L
  have hS := hD.size
  have hb : e.InBox L.1 L.2 D.xm D.xp ↔ meets e L ∧ D.inRange e := by unfold Ev.InBox meets inRange; tauto
  have hrun : e.app st.P = runEv P (pre ++ [e]) := by rw [runEv_append, ← hP]; rfl
  unfold step
  by_cases hr : D.inRange e
  · rw [ite_eq_left hr]
    by_cases hm : meets e L
    · by_cases ha : st.age L + 1 = D.S
      · exact ⟨pre ++ [e], [], by simp, by simp only [hm, ha, true_and, ite_true, hrun], by simp [inBox, hm, ha], by
          simp only [hm, ha, ite_true]; omega⟩
      · refine ⟨p, q ++ [e], by rw [h1, List.append_assoc], by simp only [ha, and_false, ite_false, h2], ?_, ?_⟩
        · rw [inBox_append, h3, ite_eq_left (hb.2 ⟨hm, hr⟩)]; simp only [hm, ha, ite_true, ite_false]
        · simp only [hm, ha, ite_true, ite_false]; omega
    · refine ⟨p, q ++ [e], by rw [h1, List.append_assoc], by simp only [hm, false_and, ite_false, h2], ?_, ?_⟩
      · rw [inBox_append, h3, ite_eq_right fun k => hm (hb.1 k).1]; simp only [hm, ite_false, add_zero]
      · simp only [hm, ite_false]; exact h4
  · rw [ite_eq_right hr]
    refine ⟨p, q ++ [e], by rw [h1, List.append_assoc], h2, ?_, h4⟩
    rw [inBox_append, h3, ite_eq_right fun k => hr (hb.1 k).2, add_zero]

/-- The route lies in the grid. -/
structure InGrid (D : RouteData r) (X n : ℕ) : Prop where
  slots : D.X = X
  low : 0 ≤ D.xm
  high : D.xp ≤ n
  src : ∀ i, 0 ≤ (D.v i).1

theorem goodAt_now (hD : D.Ok) (hg : D.InGrid X n) (hG : GoodHist χ X n P es) {pre suf : List Ev}
    (he : es = pre ++ suf) {st : RouteSt r} (h : D.BirthOk P pre st) : D.GoodAt χ st (runEv P pre) := by
  intro i L hL η hη
  obtain ⟨p, q, h1, h2, h3, h4⟩ := h L
  obtain ⟨k1, k2, -, k4⟩ := pathOk_ge (hD.paths i) L hL
  have := hG p q suf (by rw [he, h1]) L.1 L.2 D.xm D.xp D.S D.S ((hg.src i).trans k1) k2.le (hg.slots ▸ k4) hg.low hD.range
    hg.high hD.size (by omega) η (by change η ∈ terms (st.birth L) _ _ _ _ _ _ at hη; rw [← h2]; exact hη)
  rw [← h1, ← h2] at this
  exact this

theorem goodAt_next (hD : D.Ok) (hg : D.InGrid X n) (hG : GoodHist χ X n P es) {pre suf : List Ev} {e : Ev}
    (he : es = pre ++ e :: suf) {st : RouteSt r} (h : D.BirthOk P pre st) : D.GoodAt χ st (runEv P (pre ++ [e])) := by
  intro i L hL η hη
  obtain ⟨p, q, h1, h2, h3, h4⟩ := h L
  obtain ⟨k1, k2, -, k4⟩ := pathOk_ge (hD.paths i) L hL
  have := hG p (q ++ [e]) suf (by rw [he, h1]; simp) L.1 L.2 D.xm D.xp D.S D.S ((hg.src i).trans k1) k2.le
    (hg.slots ▸ k4) hg.low hD.range hg.high hD.size (by rw [inBox_append]; split_ifs <;> omega) η
    (by change η ∈ terms (st.birth L) _ _ _ _ _ _ at hη; rw [← h2]; exact hη)
  rw [← List.append_assoc, ← h1, ← h2] at this
  exact this

/-- **Lemma "All pairs" gives the hypothesis of Lemma "Routes"**, for a route that begins after the events `pre`. -/
theorem allGood_of_hist (hD : D.Ok) (hg : D.InGrid X n) (hG : GoodHist χ X n P es) : ∀ (suf pre : List Ev)
    (st : RouteSt r), es = pre ++ suf → D.BirthOk P pre st → st.P = runEv P pre → D.AllGood χ st suf
  | [], pre, st, he, h, hP => by
    change D.GoodAt χ st st.P
    rw [hP]; exact goodAt_now hD hg hG he h
  | e :: suf, pre, st, he, h, hP => by
    refine ⟨by rw [hP]; exact goodAt_now hD hg hG he h, fun _ => ?_, ?_⟩
    · rw [show e.app st.P = runEv P (pre ++ [e]) by rw [runEv_append, ← hP]; rfl]
      exact goodAt_next hD hg hG he h
    · exact allGood_of_hist hD hg hG suf (pre ++ [e]) _ (by rw [he]; simp) (step_birth hD h hP) (by
        rw [step_P, runEv_append, ← hP]; rfl)

end RouteData

/-! ### Low rectangles -/

namespace LowData
variable {D : LowData}

theorem renew_birth (hD : D.Ok) {pre : List Ev} {st : LowSt} (h : D.fwd.BirthOk P pre st.f) (hP : st.P = runEv P pre) :
    D.fwd.BirthOk P pre (D.renew st) := by
  intro L
  have hS : 1 ≤ D.fwd.S := (fwd_ok hD).size
  unfold renew
  by_cases c : D.S ≤ 2 * st.f.age L
  · exact ⟨pre, [], by simp, by simp only [c, ite_true, hP], by simp [inBox, c], by simp only [c, ite_true]; omega⟩
  · obtain ⟨p, q, h1, h2, h3, h4⟩ := h L
    exact ⟨p, q, h1, by simp only [c, ite_false, h2], by simp only [c, ite_false, h3], by simp only [c, ite_false]; exact h4⟩

/-- **Lemma "All pairs" gives the hypothesis of Lemma "Replay"**, for an epoch that begins after the events `pre`. -/
theorem allGood_of_hist (hD : D.Ok) (hX : D.X = X) (hn : D.n = n) (h0 : 0 ≤ D.x₁) (h1 : D.z₂ ≤ n)
    (hG : GoodHist χ X n P es) (hG' : GoodHist χ X n (turn X n P) (es.map (Ev.turn X n))) :
    ∀ (suf pre : List Ev) (st : LowSt), es = pre ++ suf → D.fwd.BirthOk P pre st.f →
      D.bwd.BirthOk (turn X n P) (pre.map (Ev.turn X n)) st.b → st.P = runEv P pre →
      st.f.P = runEv P pre → st.b.P = runEv (turn X n P) (pre.map (Ev.turn X n)) → D.AllGood χ st suf := by
  have gF : D.fwd.InGrid X n := ⟨hX, h0, h1, fun _ => le_rfl⟩
  have gB : D.bwd.InGrid X n := by
    have := hD.starts; have := hD.ends
    refine ⟨hX, ?_, ?_, fun _ => ?_⟩
    · change 0 ≤ D.n - D.μ; omega
    · change D.n - D.x₁ ≤ n; omega
    · change 0 ≤ D.X - D.X; omega
  intro suf
  induction suf with
  | nil =>
    intro pre st he b1 b2 p1 p2 p3
    refine ⟨by rw [p1]; exact RouteData.goodAt_now (fwd_ok hD) gF hG he b1, ?_⟩
    rw [p3]
    exact RouteData.goodAt_now (bwd_ok hD) gB hG' (suf := []) (by rw [he]; simp) b2
  | cons e suf ih =>
    intro pre st he b1 b2 p1 p2 p3
    have he' : es.map (Ev.turn X n) = pre.map (Ev.turn X n) ++ e.turn X n :: suf.map (Ev.turn X n) := by rw [he]; simp
    have p1' : e.app st.P = runEv P (pre ++ [e]) := by rw [runEv_append, ← p1]; rfl
    have p3' : (e.turn X n).app st.b.P = runEv (turn X n P) ((pre ++ [e]).map (Ev.turn X n)) := by
      rw [List.map_append, runEv_append, ← p3]; rfl
    refine ⟨by rw [p1]; exact RouteData.goodAt_now (fwd_ok hD) gF hG he b1,
      by rw [p3]; exact RouteData.goodAt_now (bwd_ok hD) gB hG' he' b2,
      fun _ => by rw [p1']; exact RouteData.goodAt_next (fwd_ok hD) gF hG he b1, fun _ => ?_, ?_⟩
    · rw [hX, hn, p3', List.map_append]; exact RouteData.goodAt_next (bwd_ok hD) gB hG' he' b2
    · have f1 := RouteData.step_birth (χ := χ) (e := e) (fwd_ok hD) b1 p2
      have f2 := RouteData.step_birth (χ := χ) (e := e.turn X n) (bwd_ok hD) b2 p3
      have q2 : (D.fwd.step χ st.f e).P = runEv P (pre ++ [e]) := by rw [RouteData.step_P, runEv_append, ← p2]; rfl
      have q3 : (D.bwd.step χ st.b (e.turn X n)).P = runEv (turn X n P) ((pre ++ [e]).map (Ev.turn X n)) := by
        rw [RouteData.step_P]; exact p3'
      have key : D.fwd.BirthOk P (pre ++ [e]) (D.step χ st e).f ∧
          D.bwd.BirthOk (turn X n P) ((pre ++ [e]).map (Ev.turn X n)) (D.step χ st e).b ∧
          (D.step χ st e).f.P = runEv P (pre ++ [e]) ∧
          (D.step χ st e).b.P = runEv (turn X n P) ((pre ++ [e]).map (Ev.turn X n)) := by
        unfold step
        simp only [hX, hn]
        have f2' : D.bwd.BirthOk (turn X n P) ((pre ++ [e]).map (Ev.turn X n)) (D.bwd.step χ st.b (e.turn X n)) := by
          rw [List.map_append]; exact f2
        split_ifs
        · exact ⟨renew_birth hD f1 p1', f2', q2, q3⟩
        · exact ⟨f1, f2', q2, q3⟩
        · exact ⟨f1, f2', q2, q3⟩
      exact ih (pre ++ [e]) _ (by rw [he]; simp) key.1 key.2.1 (by rw [step_P]; exact p1') key.2.2.1 key.2.2.2

end LowData
end RangeLIS.PaperText.Below
