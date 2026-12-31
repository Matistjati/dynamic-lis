import RangeLIS.PaperText.FReplayQuery

/-!
# Lemma "Replay" (a section of an earlier version of the text, `lem:replay`)
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {P P' : Finset Pt} {Q : ℕ} {χ : Fin Q → ℕ}

namespace LowData
variable {D : LowData} {st : LowSt} {e : Ev}

/-- What is true at every date: both routes are right; "at such a date every piece has had fewer than `S/2` events, and
until the next date at most `G ≤ S/2` follow"; the saved states are right for the points `Ps` of the last date of `Save`;
the log leads from `Ps` to the present points. -/
structure Inv (D : LowData) (χ : Fin Q → ℕ) (st : LowSt) (Ps : Finset Pt) : Prop where
  one : OneEach st.P
  fP : st.f.P = st.P
  bP : st.b.P = turn D.X D.n st.P
  fInv : D.fwd.Inv st.f
  bInv : D.bwd.Inv st.b
  young : ∀ L, 2 * st.f.age L < D.S + 2 * st.log.length
  short : st.log.length < D.G
  saved : ∀ x, D.x₁ ≤ x → x < D.μ → D.ArtState st.f.birth Ps x (pick x [] st.saved)
  log : D.LogOk χ st.f.birth Ps st.log st.P

/-- "Its profile at the last cut gives `T(x,μ)` for all `x ∈ [x₁,μ]`": `T(s,μ)` is a score of the turned grid. -/
theorem turned (P : Finset Pt) (X n μ s : ℤ) :
    ch (turn X n P) (turnV X n (X, μ)) (X, n - s) = tr P 0 X s μ := by
  have := ch_turn (X := X) (n := n) P (0, s) (X, μ)
  rw [show turnV X n ((0, s) : Pt) = (X, n - s) by simp [turnV]] at this
  exact this

/-- "So at any time we know the function `q`". -/
theorem q_eq (bP : st.b.P = turn D.X D.n st.P) (bInv : D.bwd.Inv st.b) {s : ℤ} (h1 : D.x₁ ≤ s) :
    D.q st s = qf st.P D.X D.μ s := by
  unfold q qf
  split_ifs with h
  · have := (bInv.right 0).2 (D.n - s) (by change D.n - D.μ ≤ _; omega) (by change _ ≤ D.n - D.x₁; omega)
    rw [this, bP]
    exact congrArg _ (turned st.P D.X D.n D.μ s)
  · rfl

/-- `Save` makes all saved states right for the present points, if the pieces are good then. -/
theorem save_inv (hD : D.Ok) (one : OneEach st.P) (fP : st.f.P = st.P) (bP : st.b.P = turn D.X D.n st.P)
    (fInv : D.fwd.Inv st.f) (bInv : D.bwd.Inv st.b) (hg : D.fwd.GoodAt χ (D.renew st) st.P) :
    D.Inv χ (D.save χ st) st.P := by
  have hgap := hD.gap
  have births : ∀ L, OneEach ((D.renew st).birth L) := by
    intro L; unfold renew; simp only; split_ifs
    · exact one
    · exact fInv.births L
  have young : ∀ L, 2 * (D.renew st).age L < D.S := by
    intro L; unfold renew; simp only; split_ifs <;> omega
  have hu : D.UseAt χ (D.renew st).birth st.P := useAt hD births (hg 0)
  have hv : D.ArtState (D.renew st).birth st.P D.x₁ (st.f.store 0) := by
    have hr := (fInv.right 0).1
    refine ⟨hr.length_eq.symm, ?_⟩
    rw [fP] at hr
    have := RouteData.state_of_right (D := D.fwd) one (D.renew st).birth le_rfl (fwd_ok hD |>.paths 0) hr
    refine isState_congr (fun s s1 _ => ?_) (fun _ _ _ _ _ _ _ => rfl) this
    rw [prof_own, lem_drops.1 s s1]
  refine ⟨one, fP, bP, ⟨by change OneEach st.f.P; rw [fP]; exact one, births, fInv.right, fun L => ?_⟩, bInv,
    young, hgap.1, fun x h1 h2 => ?_, Same.refl _ _ _⟩
  · have := young L; change (D.renew st).age L < D.S; omega
  · change D.ArtState (D.renew st).birth st.P x (pick x [] ((D.x₁, st.f.store 0) :: _))
    unfold pick
    rw [ite_eq_left h1]
    have sorted := (((Ioo D.x₁ D.μ).filter fun x => D.q st x = D.q st (x - 1) - 1).sortedLT_sort).pairwise
    refine saveLoop_spec one hu hD.ends _ _ D.x₁ le_rfl hv sorted (fun y => ?_) x h1 h2
    rw [Finset.mem_sort, mem_filter, mem_Ioo, and_congr_right_iff]
    intro hy
    rw [q_eq bP bInv hy.1.le, q_eq bP bInv (by omega)]

theorem start_inv (hD : D.Ok) (h0 : OneEach P) (hg : D.fwd.GoodAt χ (D.start χ P).f P) :
    D.Inv χ (D.start χ P) P :=
  save_inv (st := ⟨P, D.fwd.start P, D.bwd.start (turn D.X D.n P), [], []⟩) hD h0 rfl rfl
    (RouteData.start_inv (fwd_ok hD) h0) (RouteData.start_inv (bwd_ok hD) (turn_one h0)) hg

theorem allGood_head : ∀ {es : List Ev} {st : LowSt}, D.AllGood χ st es →
    D.fwd.GoodAt χ st.f st.P ∧ D.bwd.GoodAt χ st.b st.b.P
  | [], _, h => h
  | _ :: _, _, h => ⟨h.1, h.2.1⟩

/-- The interval that is written into the log is that of the change of `q`. -/
theorem qChange_spec (hD : D.Ok) (h : D.Inv χ st P') (he : e.Ok st.P) (g1 : D.bwd.GoodAt χ st.b st.b.P)
    (g2 : D.bwd.inRange (e.turn D.X D.n) → D.bwd.GoodAt χ st.b ((e.turn D.X D.n).app st.b.P)) :
    Conv (D.qChange χ st e) ∧ (∀ s ∈ D.qChange χ st e, D.x₁ ≤ s ∧ s ≤ D.μ) ∧
    ∀ s, D.x₁ ≤ s → qf (e.app st.P) D.X D.μ s = chg (qf st.P D.X D.μ) (D.qChange χ st e) e.sgn s := by
  have hr : D.bwd.inRange (e.turn D.X D.n) ↔ D.x₁ < e.c.2 ∧ e.c.2 ≤ D.μ := by
    change D.n - D.μ < D.n + 1 - e.c.2 ∧ D.n + 1 - e.c.2 ≤ D.n - D.x₁ ↔ _
    omega
  unfold qChange
  split_ifs with hin
  · have he' : (e.turn D.X D.n).Ok st.b.P := by rw [h.bP]; exact turn_ok he
    obtain ⟨-, w2, w3, w4, -⟩ := RouteData.work_spec (bwd_ok hD) h.bInv he' g1 (g2 hin) 0
    set J := (D.bwd.work χ st.b (e.turn D.X D.n) 0).2.1
    have mem : ∀ s, s ∈ J.image (fun z => D.n - z) ↔ D.n - s ∈ J := by
      intro s
      rw [mem_image]
      constructor
      · rintro ⟨z, hz, rfl⟩; simpa using hz
      · intro hs; exact ⟨D.n - s, hs, by ring⟩
    have rng : ∀ s ∈ J.image (fun z => D.n - z), D.x₁ ≤ s ∧ s ≤ D.μ := by
      intro s hs
      have k : D.n - D.μ ≤ D.n - s ∧ D.n - s ≤ D.n - D.x₁ := w4 _ ((mem s).1 hs)
      omega
    refine ⟨fun x hx z hz y y1 y2 => ?_, rng, fun s s1 => ?_⟩
    · rw [mem] at *
      exact w3 _ hz _ hx _ (by omega) (by omega)
    · by_cases c : s ≤ D.μ
      · have k := w2 (D.n - s) (by change D.n - D.μ ≤ _; omega) (by change _ ≤ D.n - D.x₁; omega)
        rw [h.bP, ← turn_app] at k
        unfold chg at k ⊢
        rw [show D.bwd.v 0 = turnV D.X D.n (D.X, D.μ) from rfl, show D.bwd.X = D.X from rfl, turned] at k
        beta_reduce at k
        rw [turned] at k
        unfold qf
        simp only [mem, c, ite_true]
        exact k
      · have hn : s ∉ J.image (fun z => D.n - z) := fun hs => c (rng s hs).2
        unfold chg qf
        rw [ite_eq_right hn, ite_eq_right c, ite_eq_right c]
  · rw [hr] at hin
    refine ⟨conv_empty, fun s hs => absurd hs (notMem_empty s), fun s s1 => ?_⟩
    rw [chg_empty]
    exact (same_event hin).qf s1 le_rfl

theorem logOk_append {birth : ℤ × ℤ → Finset Pt} {I : Finset ℤ} (he : e.Ok P) (hP : OneEach P) (hI : Conv I)
    (hIr : ∀ s ∈ I, D.x₁ ≤ s ∧ s ≤ D.μ)
    (hq : ∀ s, D.x₁ ≤ s → qf (e.app P) D.X D.μ s = chg (qf P D.X D.μ) I e.sgn s)
    (u1 : D.UseAt χ birth P) (u2 : D.UseAt χ birth (e.app P)) :
    ∀ (log : List (Finset ℤ × ℤ × Ticket)) (Ps : Finset Pt), D.LogOk χ birth Ps log P →
      D.LogOk χ birth Ps (log ++ [(I, e.sgn, e.ticket P)]) (e.app P)
  | [], _, h => ⟨e, P, rfl, rfl, he, hP, h, hI, hIr, fun s s1 _ => hq s s1, u1, u2, Same.refl _ _ _⟩
  | (_, _, _) :: log, _, ⟨f, P₁, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, h⟩ =>
    ⟨f, P₁, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, logOk_append he hP hI hIr hq u1 u2 log _ h⟩

theorem logOk_same {birth : ℤ × ℤ → Finset Pt} (hs : Same D.x₁ D.z₂ P P') :
    ∀ (log : List (Finset ℤ × ℤ × Ticket)) (Ps : Finset Pt), D.LogOk χ birth Ps log P → D.LogOk χ birth Ps log P'
  | [], _, h => h.trans hs
  | (_, _, _) :: log, _, ⟨f, P₁, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, h⟩ =>
    ⟨f, P₁, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, logOk_same hs log _ h⟩

/-- **"No piece is built again between two dates of `Save`"**: "in the forward route the last line of `Route` is never
needed". -/
theorem no_rebuild (hD : D.Ok) (h : D.Inv χ st P') (e : Ev) : (D.fwd.step χ st.f e).birth = st.f.birth ∧
    ∀ L, (D.fwd.step χ st.f e).age L ≤ st.f.age L + 1 := by
  have hgap := hD.gap
  have hn : ∀ L, st.f.age L + 1 ≠ D.fwd.S := by
    intro L
    have h1 := h.young L
    have h2 := h.short
    change st.f.age L + 1 ≠ D.S
    omega
  unfold RouteData.step
  split_ifs with hr
  · refine ⟨funext fun L => ?_, fun L => ?_⟩
    · simp only; rw [ite_eq_right fun hc => hn L hc.2]
    · simp only; split_ifs <;> omega
  · exact ⟨rfl, fun L => Nat.le_succ _⟩

end LowData
end RangeLIS.PaperText.Below
