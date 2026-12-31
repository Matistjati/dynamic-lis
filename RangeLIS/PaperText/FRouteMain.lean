import RangeLIS.PaperText.FRoute
import RangeLIS.PaperText.FTurn

/-!
# Lemma "Routes" (a section of an earlier version of the text, `lem:route`)
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {P : Finset Pt} {v : Pt} {a z : ℤ} {e : Ev}

theorem ch_event (he : e.Ok P) {u v : Pt} (h : ¬ (u ≺ e.c ∧ e.c ≤ v)) : ch (e.app P) u v = ch P u v := by
  have k : ch (e.lo P) u v = ch (e.hi P) u v := by rw [Ev.lo_eq]; exact ch_erase_eq h
  rcases Ev.states he with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · rw [h2, ← k, ← h1]
  · rw [h2, k, ← h1]

/-- "At the slot of `v` itself it is `0`." -/
theorem prof_own (P : Finset Pt) (v : Pt) : prof P v v.1 = fun _ => 0 := by
  funext s; unfold prof; rw [ch_zero (u := v) (v := (v.1, s)) fun h => lt_irrefl _ h.1]; rfl

theorem zip_parts : ∀ C : Chain, (C.map Prod.fst).zip (C.map Prod.snd) = C
  | [] => rfl
  | _ :: C => by rw [List.map_cons, List.map_cons, List.zip_cons_cons, zip_parts C]

variable {Q : ℕ} {χ : Fin Q → ℕ}

theorem event_none {l : ℤ} {t : Ticket} : ∀ {C : Chain}, (∀ x ∈ C, ¬ (x.1.a < t.c.1 ∧ t.c.1 ≤ x.1.b)) →
    event χ l t C = (C, ∅, 0)
  | [], _ => rfl
  | (pc, ω) :: C, h => by
    rw [event_miss χ l (h _ List.mem_cons_self), event_none fun x hx => h x (List.mem_cons_of_mem _ hx)]

namespace RouteData
variable {r : ℕ} {D : RouteData r} {st : RouteSt r}

theorem chain_fst {birth : ℤ × ℤ → Finset Pt} {i : Fin r} {vs : List (ℤ → ℤ)} (h : vs.length = (D.path i).length) :
    (D.chain birth i vs).map Prod.fst = (D.path i).map (D.piece birth) := by
  unfold chain; exact List.map_fst_zip (by simp [h])

/-- The work for one source: it returns the interval on which the profile at `X` changes, "with the sign", and makes the
versions for the new state.  The number of piece operations is at most the number of the pieces of the path that
contain the slot or lie to the right of it, and `0` for a source that is not to the left of the slot. -/
theorem work_spec (hD : D.Ok) (h : D.Inv st) (he : e.Ok st.P) (g1 : D.GoodAt χ st st.P)
    (g2 : D.GoodAt χ st (e.app st.P)) (i : Fin r) :
    List.Forall₂ (fun L ω => ∀ s, (D.v i).2 ≤ s → s ≤ D.xp → ω s = (ch (e.app st.P) (D.v i) (L.1, s) : ℤ))
      (D.path i) ((D.work χ st e i).1.map Prod.snd) ∧
    (∀ z, (D.v i).2 ≤ z → z ≤ D.xp → (ch (e.app st.P) (D.v i) (D.X, z) : ℤ) =
      chg (fun z => ch st.P (D.v i) (D.X, z)) (D.work χ st e i).2.1 e.sgn z) ∧
    Conv (D.work χ st e i).2.1 ∧ (∀ s ∈ (D.work χ st e i).2.1, (D.v i).2 ≤ s ∧ s ≤ D.xp) ∧
    (D.work χ st e i).2.2 ≤ (if (D.v i).1 < e.c.1 then ((D.path i).filter fun L => e.c.1 ≤ L.2).length else 0) := by
  have hr := h.right i
  have hlen := hr.1.length_eq
  have hf := chain_fst (D := D) (birth := st.birth) hlen.symm
  have mem : ∀ x ∈ D.chain st.birth i (st.store i), ∃ L ∈ D.path i, x.1 = D.piece st.birth L := by
    intro x hx
    have : x.1 ∈ (D.path i).map (D.piece st.birth) := by rw [← hf]; exact List.mem_map_of_mem hx
    obtain ⟨L, hL, e⟩ := List.mem_map.1 this
    exact ⟨L, hL, e.symm⟩
  have fit : ∀ P, D.GoodAt χ st P → ∀ x ∈ D.chain st.birth i (st.store i), Fit χ P (D.v i).2 D.xp x.1 := by
    intro P g x hx
    obtain ⟨L, hL, e⟩ := mem x hx
    rw [e]
    exact ⟨piece_valid hD h.births hL, g i L hL, (hD.inside i).1, rfl⟩
  have hP' := Ev.one_app h.one he
  have adj : Adj D.X (D.v i).1 ((D.chain st.birth i (st.store i)).map Prod.fst) := by
    rw [hf]; exact adj_of_path _ (hD.paths i)
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := event_spec h.one he (fit _ g1) (fit _ g2) adj
    (state_of_right h.one st.birth le_rfl (hD.paths i) hr.1)
  rw [hf] at w2 w5 w6
  have own : prof st.P (D.v i) (D.v i).1 = prof (e.app st.P) (D.v i) (D.v i).1 := by rw [prof_own, prof_own]
  refine ⟨?_, fun z z1 z2 => ?_, w3, w4, ?_⟩
  · refine right_of_state (D := D) hP' st.birth le_rfl (hD.paths i) ?_ ?_
    · have := congrArg List.length w5
      rw [List.length_map, List.length_map] at this
      rw [List.length_map]; exact this
    · rw [← w5, ← own]
      exact (zip_parts _).symm ▸ w1
  · have k := w2 z z1 z2
    rw [own, endOut_path hP' st.birth le_rfl (hD.paths i) z z1 z2] at k
    rw [show ((ch (e.app st.P) (D.v i) (D.X, z) : ℕ) : ℤ) = prof (e.app st.P) (D.v i) D.X z from rfl, k]
    refine chg_congr ?_
    rw [← own, endOut_path h.one st.birth le_rfl (hD.paths i) z z1 z2]; rfl
  · split_ifs with hc
    · refine w6.trans (le_of_eq ?_)
      rw [List.filter_map, List.length_map]
      rfl
    · unfold work
      rw [event_none fun x hx hn => ?_]
      obtain ⟨L, hL, e'⟩ := mem x hx
      rw [e'] at hn
      have h1 := (pathOk_ge (hD.paths i) L hL).1
      have h2 : L.1 < e.c.1 := hn.1
      omega

/-- After every event all profiles are right again. -/
theorem step_inv (hD : D.Ok) (h : D.Inv st) (he : e.Ok st.P) (g1 : D.GoodAt χ st st.P)
    (g2 : D.inRange e → D.GoodAt χ st (e.app st.P)) : D.Inv (D.step χ st e) := by
  have hP' := Ev.one_app h.one he
  unfold step
  split_ifs with hr
  · refine ⟨hP', fun L => ?_, fun i => ?_, fun L => ?_⟩
    · simp only; split_ifs
      · exact hP'
      · exact h.births L
    · obtain ⟨w1, w2, -, -, -⟩ := work_spec hD h he g1 (g2 hr) i
      refine ⟨w1, fun z z1 z2 => ?_⟩
      simp only
      rw [w2 z z1 z2]
      exact chg_congr ((h.right i).2 z z1 z2)
    · have := h.young L
      simp only; split_ifs <;> omega
  · -- "Only points with heights in `(x₋,x₊]` belong to the route."
    have key : ∀ i a s, s ≤ D.xp → ch (e.app st.P) (D.v i) (a, s) = ch st.P (D.v i) (a, s) := fun i a s hs =>
      ch_event he fun hn => hr ⟨(hD.inside i).1.trans_lt hn.1.2, hn.2.2.trans hs⟩
    refine ⟨hP', h.births, fun i => ⟨?_, fun z z1 z2 => ?_⟩, h.young⟩
    · exact (h.right i).1.imp fun L ω hω s s1 s2 => by
        rw [hω s s1 s2]; simp only; rw [key i _ _ s2]
    · rw [(h.right i).2 z z1 z2]; simp only; rw [key i _ _ z2]

theorem start_inv (hD : D.Ok) (h0 : OneEach P) : D.Inv (D.start P) where
  one := h0
  births _ := h0
  right i := ⟨by
    unfold start
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun L _ s _ _ => rfl, fun _ _ _ => rfl⟩
  young _ := hD.size

theorem step_P (st : RouteSt r) (e : Ev) : (D.step χ st e).P = e.app st.P := by unfold step; split_ifs <;> rfl

theorem run_P : ∀ (es : List Ev) (st : RouteSt r), (D.run χ st es).P = runEv st.P es
  | [], _ => rfl
  | e :: es, st => by
    change (D.run χ (D.step χ st e) es).P = _
    rw [run_P es, step_P]; rfl

theorem run_inv (hD : D.Ok) : ∀ {es : List Ev} {st : RouteSt r}, D.Inv st → OkRun st.P es → D.AllGood χ st es →
    D.Inv (D.run χ st es)
  | [], _, h, _, _ => h
  | e :: es, st, h, hr, hg =>
    run_inv hD (es := es) (step_inv hD h hr.1 hg.1 hg.2.1) (by rw [step_P]; exact hr.2) hg.2.2

theorem allGood_append : ∀ {es fs : List Ev} {st : RouteSt r}, D.AllGood χ st (es ++ fs) →
    D.AllGood χ (D.run χ st es) fs
  | [], _, _, h => h
  | _ :: es, _, _, h => allGood_append (es := es) h.2.2

/-- The events that count for the age of the piece on the slab `L`. -/
def hitsOf (D : RouteData r) (es : List Ev) (L : ℤ × ℤ) : ℕ := (es.filter fun e => D.inRange e ∧ meets e L).length

/-- "So a piece is built again … which is paid by the `S` events in it": between two births of a piece there are exactly
`S` events in it. -/
theorem built_age (hS : 1 ≤ D.S) (L : ℤ × ℤ) : ∀ (es : List Ev) (st : RouteSt r),
    (D.run χ st es).built L * D.S + (D.run χ st es).age L = st.built L * D.S + st.age L + D.hitsOf es L
  | [], _ => rfl
  | e :: es, st => by
    change (D.run χ (D.step χ st e) es).built L * D.S + (D.run χ (D.step χ st e) es).age L = _
    rw [built_age hS L es]
    unfold hitsOf
    rw [List.filter_cons]
    unfold step
    by_cases h1 : D.inRange e
    · by_cases h2 : meets e L
      · by_cases h3 : st.age L + 1 = D.S
        · have : (st.built L + 1) * D.S = st.built L * D.S + D.S := by ring
          simp [h1, h2, h3, this]; omega
        · simp [h1, h2, h3]; omega
      · simp [h1, h2]
    · simp [h1]

end RouteData

open RouteData

variable {r : ℕ} {D : RouteData r}

/-- **Lemma "Routes"** (`lem:route`), the state.  "Suppose that all high rectangles of the pieces are good at all dates
since the birth of the route.  Then all profiles are right after every event."  `es` is any sequence of possible events
since the birth with the points `P₀`.  Also: a copy of a piece never has `S` events or more, and the piece was built
again exactly once for each `S` events in it.
Difference: the times `Õ(m+gS)` and `Õ(S+Π_c)` are not here; for them see `lem_route_event` (the number of piece
operations), and the step counts `BelowHalf.Route.Family.build_spec` and `push_spec`. -/
theorem lem_route (hD : D.Ok) {P₀ : Finset Pt} (h0 : OneEach P₀) {es : List Ev} (hr : OkRun P₀ es)
    (hg : D.AllGood χ (D.start P₀) es) :
    (D.run χ (D.start P₀) es).P = runEv P₀ es ∧ D.Right (D.run χ (D.start P₀) es) ∧
    ∀ L, (D.run χ (D.start P₀) es).built L * D.S + (D.run χ (D.start P₀) es).age L = D.hitsOf es L ∧
      (D.run χ (D.start P₀) es).age L < D.S := by
  have h := run_inv hD (start_inv hD h0) hr hg
  refine ⟨run_P _ _, h.right, fun L => ⟨?_, h.young L⟩⟩
  rw [built_age hD.size]
  simp [start]

/-- **Lemma "Routes"**, one event `e` after the events `es`: "The event also returns … for each source the interval on
which its profile at `X` changes, with the sign", and the number of piece operations (tickets applied and inputs changed)
is at most `Π_c`. -/
theorem lem_route_event (hD : D.Ok) {P₀ : Finset Pt} (h0 : OneEach P₀) {es : List Ev} {e : Ev}
    (hr : OkRun P₀ (es ++ [e])) (hg : D.AllGood χ (D.start P₀) (es ++ [e])) (hin : D.inRange e) :
    let st := D.run χ (D.start P₀) es
    (∀ i, Conv (D.work χ st e i).2.1 ∧ (∀ s ∈ (D.work χ st e i).2.1, (D.v i).2 ≤ s ∧ s ≤ D.xp) ∧
      ∀ z, (D.v i).2 ≤ z → z ≤ D.xp → (ch (runEv P₀ (es ++ [e])) (D.v i) (D.X, z) : ℤ) =
        ch (runEv P₀ es) (D.v i) (D.X, z) + if z ∈ (D.work χ st e i).2.1 then e.sgn else 0) ∧
    ∑ i, (D.work χ st e i).2.2 ≤ D.pairs e.c.1 := by
  intro st
  rw [okRun_append] at hr
  have hs : st.P = runEv P₀ es := run_P _ _
  have hg' := allGood_append hg
  have key := work_spec hD (st := st) (e := e) (χ := χ) (run_inv hD (start_inv hD h0) hr.1 (by
    have : ∀ {es : List Ev} {st : RouteSt r}, D.AllGood χ st (es ++ [e]) → D.AllGood χ st es := by
      intro es
      induction es with
      | nil => intro st h; exact h.1
      | cons f es ih => intro st h; exact ⟨h.1, h.2.1, ih h.2.2⟩
    exact this hg)) (by rw [hs]; exact hr.2.1) hg'.1 (hg'.2.1 hin)
  constructor
  · intro i
    obtain ⟨-, w2, w3, w4, -⟩ := key i
    refine ⟨w3, w4, fun z z1 z2 => ?_⟩
    rw [runEv_append, ← hs]
    have := w2 z z1 z2
    rw [show runEv st.P [e] = e.app st.P from rfl, this]
    unfold chg; split_ifs <;> simp
  · unfold pairs
    rw [sum_filter]
    exact sum_le_sum fun i _ => (key i).2.2.2.2

end RangeLIS.PaperText.Below
