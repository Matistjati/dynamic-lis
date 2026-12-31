import RangeLIS.PaperText.FReplay

/-!
# Lemma "Replay" (a section of an earlier version of the text, `lem:replay`), the theorem
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {P : Finset Pt} {Q : ℕ} {χ : Fin Q → ℕ}

namespace LowData
variable {D : LowData} {st : LowSt} {e : Ev}

/-- One event keeps the invariant. -/
theorem step_inv (hD : D.Ok) {Ps : Finset Pt} (h : D.Inv χ st Ps) (he : e.Ok st.P)
    (g1 : D.fwd.GoodAt χ st.f st.P) (g2 : D.bwd.GoodAt χ st.b st.b.P)
    (g3 : D.fwd.inRange e → D.fwd.GoodAt χ st.f (e.app st.P))
    (g4 : D.bwd.inRange (e.turn D.X D.n) → D.bwd.GoodAt χ st.b ((e.turn D.X D.n).app st.b.P))
    (g5 : D.fwd.GoodAt χ (D.step χ st e).f (D.step χ st e).P) : ∃ Ps', D.Inv χ (D.step χ st e) Ps' := by
  have hgap := hD.gap
  have one := Ev.one_app h.one he
  have he' : (e.turn D.X D.n).Ok st.b.P := by rw [h.bP]; exact turn_ok he
  have fI : D.fwd.Inv (D.fwd.step χ st.f e) := RouteData.step_inv (fwd_ok hD) h.fInv (by rw [h.fP]; exact he)
    (by rw [h.fP]; exact g1) (by rw [h.fP]; exact g3)
  have bI : D.bwd.Inv (D.bwd.step χ st.b (e.turn D.X D.n)) := RouteData.step_inv (bwd_ok hD) h.bInv he' g2 g4
  have fP : (D.fwd.step χ st.f e).P = e.app st.P := by rw [RouteData.step_P, h.fP]
  have bP : (D.bwd.step χ st.b (e.turn D.X D.n)).P = turn D.X D.n (e.app st.P) := by
    rw [RouteData.step_P, h.bP, turn_app]
  obtain ⟨nb, na⟩ := no_rebuild hD h e
  unfold step at g5 ⊢
  simp only at g5 ⊢
  by_cases hr : D.fwd.inRange e
  · rw [ite_eq_left hr] at g5 ⊢
    by_cases hs : st.log.length + 1 = D.G
    · -- a date of `Save`
      rw [ite_eq_left hs] at g5 ⊢
      exact ⟨_, save_inv (st := ⟨e.app st.P, D.fwd.step χ st.f e, D.bwd.step χ st.b (e.turn D.X D.n), st.saved,
        st.log ++ [(D.qChange χ st e, e.sgn, e.ticket st.P)]⟩) hD one fP bP fI bI g5⟩
    · rw [ite_eq_right hs] at g5 ⊢
      obtain ⟨q1, q2, q3⟩ := qChange_spec hD h he g2 g4
      refine ⟨Ps, one, fP, bP, fI, bI, fun L => ?_, ?_, fun x h1 h2 => ?_, ?_⟩
      · have := h.young L; have := na L
        simp only [List.length_append, List.length_singleton]; omega
      · have := h.short
        simp only [List.length_append, List.length_singleton]; omega
      · simp only; rw [nb]; exact h.saved x h1 h2
      · simp only; rw [nb]
        exact logOk_append he h.one q1 q2 q3 (useAt hD h.fInv.births (g1 0)) (useAt hD h.fInv.births (g3 hr 0)) _ _ h.log
  · -- an event outside the span
    rw [ite_eq_right hr] at g5 ⊢
    refine ⟨Ps, one, fP, bP, fI, bI, fun L => ?_, h.short, fun x h1 h2 => ?_, ?_⟩
    · have := h.young L
      have : (D.fwd.step χ st.f e).age L = st.f.age L := by unfold RouteData.step; rw [ite_eq_right hr]
      simp only; omega
    · simp only; rw [nb]; exact h.saved x h1 h2
    · simp only; rw [nb]; exact logOk_same (same_event hr) _ _ h.log

theorem step_P (st : LowSt) (e : Ev) : (D.step χ st e).P = e.app st.P := by
  unfold step; simp only; split_ifs <;> rfl

theorem run_P : ∀ (es : List Ev) (st : LowSt), (D.run χ st es).P = runEv st.P es
  | [], _ => rfl
  | e :: es, st => by
    change (D.run χ (D.step χ st e) es).P = _
    rw [run_P es, step_P]; rfl

theorem run_inv (hD : D.Ok) : ∀ {es : List Ev} {st : LowSt} {Ps : Finset Pt}, D.Inv χ st Ps → OkRun st.P es →
    D.AllGood χ st es → (∃ Ps', D.Inv χ (D.run χ st es) Ps') ∧ D.fwd.GoodAt χ (D.run χ st es).f (D.run χ st es).P
  | [], _, Ps, h, _, hg => ⟨⟨Ps, h⟩, hg.1⟩
  | e :: es, st, Ps, h, hr, hg => by
    obtain ⟨g1, g2, g3, g4, g5⟩ := hg
    obtain ⟨Ps', h'⟩ := step_inv hD h hr.1 g1 g2 g3 g4 (allGood_head g5).1
    exact run_inv hD (es := es) h' (by rw [step_P]; exact hr.2) g5

end LowData

open LowData

/-- **Lemma "Replay"** (`lem:replay`).  "Suppose that all high rectangles of the pieces of *both* routes were good at all
dates since the start of the epoch.  Then `LowQuery(x,z)` returns `T(x,z)`.  It takes
`Õ(GR) = Õ(R⁴)` time."  (With `S = R⁴` this is `Õ(S)`.)
`P₀` are the points at the start of the epoch, `es` all events since then (also those outside the span), `T` is the
transfer of all slots for the present points.  For the time: at most `2g` piece operations in each round, `g` the number
of pieces of the forward route, and fewer than `G` rounds.
Difference: none in what is computed.  `D.Ok` has `1 ≤ G`, `2G ≤ S`, `x₁ < μ ≤ z₂`, `X > 0`, and that both paths consist of
adjacent pieces with at most `S²` slots that cover `1,…,X`.  The step count is `BelowHalf.Route.Low.ask_spec`. -/
theorem lem_replay {D : LowData} (hD : D.Ok) {P₀ : Finset Pt} (h0 : OneEach P₀) {es : List Ev} (hr : OkRun P₀ es)
    (hg : D.AllGood χ (D.start χ P₀) es) {x z : ℤ} (h1 : D.x₁ ≤ x) (h2 : x < D.μ) (h3 : D.μ ≤ z) (h4 : z ≤ D.z₂) :
    (D.query χ (D.run χ (D.start χ P₀) es) x z).1 = ((tr (runEv P₀ es) 0 D.X x z : ℤ) : WithBot ℤ) ∧
    (D.query χ (D.run χ (D.start χ P₀) es) x z).2 ≤
      2 * D.pathF.length * (D.run χ (D.start χ P₀) es).log.length ∧
    (D.run χ (D.start χ P₀) es).log.length < D.G := by
  obtain ⟨⟨Ps, h⟩, g⟩ := run_inv hD (LowData.start_inv hD h0 (allGood_head hg).1) hr hg
  have hP : (D.run χ (D.start χ P₀) es).P = runEv P₀ es := LowData.run_P _ _
  set st := D.run χ (D.start χ P₀) es
  obtain ⟨⟨r1, r2⟩, r3⟩ := replay_spec hD h1 h2 st.log Ps (pick x [] st.saved) (h.saved x h1 h2) h.log
  refine ⟨?_, r3, h.short⟩
  have hz : D.x₁ ≤ z := (h1.trans_lt h2).le.trans h3
  have hu := useAt hD h.fInv.births (g 0)
  have parts := chain_parts (D := D) (birth := st.f.birth) r1
  have ne : D.pathF ≠ [] := by
    intro e
    have := hD.pathsF
    rw [e] at this
    exact hD.slots.ne this
  change D.outputAt χ st.P z (D.fwd.chain st.f.birth 0 (D.replay χ st.f.birth x (pick x [] st.saved) st.log).1) = _
  rw [outputAt_spec h.one hz h4 _ _ (fun e => ?_) (hu _) r2]
  · rw [parts, endOut_all h.one D.fwd st.f.birth hz D.pathF 0 _ hD.pathsF ne, ← out_coe hz,
      lem_artificial h.one hD.slots.le h1 h2 h3, hP]
  · rw [e] at parts
    exact ne (List.map_eq_nil_iff.1 parts.symm)

end RangeLIS.PaperText.Below
