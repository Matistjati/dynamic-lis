import RangeLIS.PaperText.EAnswersEpoch
import RangeLIS.PaperText.EGrid

/-!
# `E*.lean`, part 37: many epochs, and the file of lem:file as the outer world of lem:below-history
-/

namespace RangeLIS.PaperText.Below
open Finset

namespace Whole

/-! ### Many epochs -/

section
variable {g : Par} {Q : ℕ} {χ : Fin Q → ℕ} {P : Finset Pt} {es : List Ev}

theorem Mem.event_new {M : Mem g χ} {e : Ev} (h : (M.2.step e).age = g.E) : M.event e = Mem.new g χ (M.2.step e).P := by unfold Mem.event; exact ite_eq_left h
theorem Mem.event_old {M : Mem g χ} {e : Ev} (h : ¬ (M.2.step e).age = g.E) : M.event e = ⟨M.1, M.2.step e⟩ := by unfold Mem.event; exact ite_eq_right h

/-- After any events there is one epoch: it began after the events `p` and has had the events `q`, fewer than `E`. -/
theorem Mem.run_form (hE : 1 ≤ g.E) (P : Finset Pt) (es : List Ev) : ∃ p q, es = p ++ q ∧ q.length < g.E ∧
    es.foldl Mem.event (Mem.new g χ P) = ⟨runEv P p, (Epoch.start g χ (runEv P p)).run q⟩ := by
  induction es using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, hE, rfl⟩
  | append_singleton es e ih =>
    obtain ⟨p, q, h1, h2, h3⟩ := ih
    have r : ((Epoch.start g χ (runEv P p)).run q).step e = (Epoch.start g χ (runEv P p)).run (q ++ [e]) := by unfold Epoch.run; rw [List.foldl_append]; rfl
    obtain ⟨a1, a2, -⟩ := Epoch.run_parts (q ++ [e]) (Epoch.start g χ (runEv P p))
    have a2' : ((Epoch.start g χ (runEv P p)).run (q ++ [e])).age = q.length + 1 := by rw [a2, List.length_append]; exact Nat.zero_add _
    rw [List.foldl_append, h3]
    change ∃ p' q', _ ∧ _ ∧ Mem.event _ e = _
    by_cases c : q.length + 1 = g.E
    · rw [Mem.event_new (by simp only; rw [r, a2']; exact c)]
      refine ⟨es ++ [e], [], by simp, hE, ?_⟩
      simp only
      rw [r, a1, h1, List.append_assoc, runEv_append P p]; rfl
    · rw [Mem.event_old (by simp only; rw [r, a2']; exact c)]
      exact ⟨p, q ++ [e], by rw [h1, List.append_assoc], by rw [List.length_append]; change q.length + 1 < _; omega, by simp only; rw [r]⟩

theorem card_grid {X n : ℕ} (h : OneEach P) (hP : InGrid X n P) : P.card ≤ n := by
  have : P.card ≤ (Icc (1 : ℤ) n).card := card_le_card_of_injOn Prod.snd (fun c hc => by have := hP c hc; simp only [coe_Icc, Set.mem_Icc]; omega) fun c hc c' hc' e => h c hc c' hc' (.inr e)
  rwa [Int.card_Icc, show ((n : ℤ) + 1 - 1).toNat = n by omega] at this

/-- the point of the event is a point of the grid -/
def EvIn (X n : ℕ) (e : Ev) : Prop := 1 ≤ e.c.1 ∧ e.c.1 ≤ X ∧ 1 ≤ e.c.2 ∧ e.c.2 ≤ n

theorem run_grid {X n : ℕ} : ∀ {es : List Ev} {P : Finset Pt}, InGrid X n P → (∀ e ∈ es, EvIn X n e) → InGrid X n (runEv P es)
  | [], _, h, _ => h
  | e :: es, P, h, h' => by
    refine run_grid (es := es) (P := e.app P) (fun c hc => ?_) fun e' he' => h' e' (by simp [he'])
    unfold Ev.app at hc
    split_ifs at hc
    · rcases mem_insert.1 hc with rfl | hc
      · exact h' e (by simp)
      · exact h c hc
    · exact h c (mem_of_mem_erase hc)

/-- **Every query is right at every date**, if all high rectangles are good while they are in use, in both grids. -/
theorem Mem.read_right (hg : g.Ok) (hP : OneEach P) (hr : OkRun P es) (hG : GoodHist χ g.X g.n P es) (hG' : GoodHist χ g.X g.n (turn g.X g.n P) (es.map (Ev.turn g.X g.n)))
    (grid : InGrid g.X g.n P) (grid' : ∀ e ∈ es, EvIn g.X g.n e) {x z : ℤ} (h1 : 0 ≤ x) (h2 : x ≤ z) (h3 : z ≤ g.n) :
    (es.foldl Mem.event (Mem.new g χ P)).read x z = tr (runEv P es) 0 g.X x z := by
  obtain ⟨p, q, e1, e2, e3⟩ := Mem.run_form (χ := χ) hg.nums.2.2.1 P es
  rw [e3]
  have := Whole.read_right (r := []) hg hP hr hG hG' (by rw [e1]; simp) e2.le
    (card_grid ((okRun_append.1 (e1 ▸ hr)).1.one hP) (run_grid grid fun e he => grid' e (by rw [e1]; simp [he]))) h1 h2 h3
  rw [e1]; exact this
end

/-! ### The file -/

open RangeLIS.BelowHalf (File buildS assignS fileRun)
open E (Cont SortedFile arr arrAfter gridPts lisT)

/-- an event of the file is an event of the points -/
def toEv (v : E.Ev) : Ev := ⟨((v.slot : ℤ), (v.pos : ℤ)), v.fill⟩

section
variable {n X : ℕ} {A : ℕ → ℤ} {c : Cont}

theorem ch_same (P : Finset Pt) (u v : Pt) : E.ch P u v = ch P u v := by
  unfold E.ch ch E.len len E.IsCh IsCh btw
  congr!

theorem one_grid (hs : SortedFile n X A c) : OneEach (gridPts n X c) := fun p hp q hq h => E.grid_onePer hs p hp q hq h

theorem in_grid (hs : SortedFile n X A c) : InGrid X n (gridPts n X c) := by
  intro d hd
  obtain ⟨j, h, e, rfl⟩ := (E.mem_gridPts hs).1 hd
  have := hs.1 j h e
  simp only; omega

/-- one event of the file, for the points -/
theorem pts_act {A' : ℕ → ℤ} {v : E.Ev} (hs : SortedFile n X A c) (hs' : SortedFile n X A' (v.act c)) (hv : v.Ok n X c) :
    gridPts n X (v.act c) = (toEv v).app (gridPts n X c) ∧ (toEv v).Ok (gridPts n X c) ∧ EvIn X n (toEv v) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, h⟩ := hv
  have rng : EvIn X n (toEv v) := by simp only [EvIn, toEv]; omega
  by_cases f : v.fill = true
  · rw [ite_eq_left f] at h
    have e : gridPts n X (v.act c) = insert ((v.slot : ℤ), (v.pos : ℤ)) (gridPts n X c) := by
      ext d
      rw [E.mem_gridPts hs', mem_insert, E.mem_gridPts hs]
      constructor
      · rintro ⟨j, k, e, rfl⟩
        rw [E.Ev.act, Function.update_apply, f] at e
        split_ifs at e with q
        · simp only [Option.some.injEq] at e; subst e; subst q; exact .inl rfl
        · exact .inr ⟨j, k, e, rfl⟩
      · rintro (rfl | ⟨j, k, e, rfl⟩)
        · exact ⟨v.slot, v.pos, by rw [E.Ev.act, Function.update_apply, f]; simp, rfl⟩
        · refine ⟨j, k, ?_, rfl⟩
          rw [E.Ev.act, Function.update_apply, ite_eq_right fun q => by rw [q, h] at e; cases e]; exact e
    refine ⟨by rw [e]; simp [Ev.app, toEv, f], ?_, rng⟩
    unfold Ev.Ok
    simp only [toEv, f, ite_true]
    refine ⟨fun hc => ?_, by rw [← e]; exact one_grid hs'⟩
    obtain ⟨j, k, e1, e2⟩ := (E.mem_gridPts hs).1 hc
    have : v.slot = j := by have := congrArg Prod.fst e2; simpa using this
    rw [← this, h] at e1; cases e1
  · have f' : v.fill = false := by simpa using f
    rw [ite_eq_right f] at h
    refine ⟨?_, ?_, rng⟩
    · ext d
      rw [E.mem_gridPts hs']
      simp only [Ev.app, toEv, f', Bool.false_eq_true, ite_false, mem_erase]
      rw [E.mem_gridPts hs]
      constructor
      · rintro ⟨j, k, e, rfl⟩
        rw [E.Ev.act, Function.update_apply, f'] at e
        simp only [Bool.false_eq_true, ite_false] at e
        split_ifs at e with q
        exact ⟨fun k' => q (by have := congrArg Prod.fst k'; simpa using this), j, k, e, rfl⟩
      · rintro ⟨ne, j, k, e, rfl⟩
        refine ⟨j, k, ?_, rfl⟩
        rw [E.Ev.act, Function.update_apply, ite_eq_right fun q => ne (by rw [q, h] at e; rw [q, Option.some.inj e])]; exact e
    · unfold Ev.Ok
      simp only [toEv, f', Bool.false_eq_true, ite_false]
      exact (E.mem_gridPts hs).2 ⟨_, _, h, rfl⟩

/-- a sequence of events of the file, for the points -/
theorem pts_run : ∀ (vs : List E.Ev) (c : Cont), (∀ x v z, vs = x ++ v :: z → v.Ok n X (E.Ev.run c x)) → (∀ x z, vs = x ++ z → ∃ A, SortedFile n X A (E.Ev.run c x)) →
    gridPts n X (E.Ev.run c vs) = runEv (gridPts n X c) (vs.map toEv) ∧ OkRun (gridPts n X c) (vs.map toEv) ∧ ∀ e ∈ vs.map toEv, EvIn X n e
  | [], _, _, _ => ⟨rfl, trivial, fun _ h => by cases h⟩
  | v :: vs, c, h1, h2 => by
    obtain ⟨A, s⟩ := h2 [] (v :: vs) rfl
    obtain ⟨A', s'⟩ := h2 [v] vs rfl
    change SortedFile n X A c at s
    obtain ⟨k1, k2, k3⟩ := pts_act (A := A) (A' := A') s s' (h1 [] v vs rfl)
    obtain ⟨i1, i2, i3⟩ := pts_run vs (v.act c) (fun x w z e => h1 (v :: x) w z (by rw [e]; rfl)) fun x z e => h2 (v :: x) z (by rw [e]; rfl)
    rw [k1] at i1 i2
    refine ⟨i1, ⟨k2, i2⟩, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact k3
    · exact i3 e he
end

end Whole
end RangeLIS.PaperText.Below
