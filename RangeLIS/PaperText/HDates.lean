import RangeLIS.PaperText.FUse

/-!
# "Good at all dates while they are in use", date by date

a section of an earlier version of the text: "A *date* is a moment before the first event or directly after an event.  A term is *in use* from its birth until its piece or its epoch is replaced, both dates included."

`lem:route` and `lem:replay` have the hypothesis `AllGood`, which goes through the events one after the other.  Here it is said date by date.  Date `k` is directly after the first `k` events, date `0` is before the first one.
The copies of the pieces that the route holds at the date `k` have to be good at the date `k`, **and also at the date `k+1`**.  If event `k+1` is the last one of a copy, so that the copy is replaced after it, then the date `k+1` is the last date of this copy; so this date is included.
(If event `k+1` is outside of the range of heights, then nothing is asked for the old copies at the date `k+1`; the points of the route are the same as before.)
-/

namespace RangeLIS.PaperText.Below
open Finset

/-- One more event. -/
theorem runEv_take {P : Finset Pt} {es : List Ev} {k : ℕ} (h : k < es.length) : runEv P (es.take (k + 1)) = es[k].app (runEv P (es.take k)) := by
  rw [List.take_succ_eq_append_getElem h, runEv_append]; rfl

/-- The events up to a date, and the next one. -/
theorem okRun_take {P : Finset Pt} {es : List Ev} (h : OkRun P es) (k : ℕ) : OkRun P (es.take k) ∧ ∀ h : k < es.length, es[k].Ok (runEv P (es.take k)) := by
  have a := h
  rw [← List.take_append_drop k es] at a
  obtain ⟨a1, a2⟩ := okRun_append.1 a
  refine ⟨a1, fun hk => ?_⟩
  rw [List.drop_eq_getElem_cons hk] at a2
  exact a2.1

variable {r Q : ℕ} {χ : Fin Q → ℕ}

/-- **The hypothesis of `lem:route`, date by date**: at every date `k` the present copies of all pieces are good, and they are still good at the next date, also those that are replaced there. -/
theorem allGood_dates {D : RouteData r} : ∀ {es : List Ev} {st : RouteSt r}, D.AllGood χ st es ↔
    ∀ k ≤ es.length, D.GoodAt χ (D.run χ st (es.take k)) (runEv st.P (es.take k)) ∧
      ∀ h : k < es.length, D.inRange es[k] → D.GoodAt χ (D.run χ st (es.take k)) (runEv st.P (es.take (k + 1)))
  | [], st => by
    refine ⟨fun h k hk => ?_, fun h => (h 0 le_rfl).1⟩
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    exact ⟨h, fun h => absurd h (Nat.lt_irrefl _)⟩
  | e :: es, st => by
    have ih := allGood_dates (D := D) (es := es) (st := D.step χ st e)
    rw [RouteData.step_P] at ih
    constructor
    · rintro ⟨h1, h2, h3⟩ k hk
      match k with
      | 0 => exact ⟨h1, fun _ => h2⟩
      | k + 1 =>
        obtain ⟨a, b⟩ := ih.1 h3 k (Nat.le_of_succ_le_succ hk)
        exact ⟨a, fun h => b (Nat.lt_of_succ_lt_succ h)⟩
    · intro h
      refine ⟨(h 0 (Nat.zero_le _)).1, (h 0 (Nat.zero_le _)).2 (Nat.succ_pos _), ih.2 fun k hk => ?_⟩
      obtain ⟨a, b⟩ := h (k + 1) (Nat.succ_le_succ hk)
      exact ⟨a, fun h => b (Nat.succ_lt_succ h)⟩

/-- **The hypothesis of `lem:replay`, date by date**, for both routes of a low rectangle: "since the start of the epoch all high rectangles of the pieces of *both* routes were good at all dates while they were in use".
The copies of the pieces at the date `k` are good at the date `k`, and at the next one, also those that are replaced there, by `Route` or by `Save`. -/
theorem allGood_dates_low {D : LowData} : ∀ {es : List Ev} {st : LowSt}, D.AllGood χ st es ↔
    ∀ k ≤ es.length, let s := D.run χ st (es.take k)
      (D.fwd.GoodAt χ s.f s.P ∧ D.bwd.GoodAt χ s.b s.b.P) ∧
      ∀ h : k < es.length, (D.fwd.inRange es[k] → D.fwd.GoodAt χ s.f (es[k].app s.P)) ∧
        (D.bwd.inRange (es[k].turn D.X D.n) → D.bwd.GoodAt χ s.b ((es[k].turn D.X D.n).app s.b.P))
  | [], st => by
    refine ⟨fun h k hk => ?_, fun h => (h 0 le_rfl).1⟩
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    exact ⟨h, fun h => absurd h (Nat.lt_irrefl _)⟩
  | e :: es, st => by
    have ih := allGood_dates_low (D := D) (es := es) (st := D.step χ st e)
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩ k hk
      match k with
      | 0 => exact ⟨⟨h1, h2⟩, fun _ => ⟨h3, h4⟩⟩
      | k + 1 =>
        obtain ⟨a, b⟩ := ih.1 h5 k (Nat.le_of_succ_le_succ hk)
        exact ⟨a, fun h => b (Nat.lt_of_succ_lt_succ h)⟩
    · intro h
      obtain ⟨⟨a, b⟩, c⟩ := h 0 (Nat.zero_le _)
      obtain ⟨c1, c2⟩ := c (Nat.succ_pos _)
      refine ⟨a, b, c1, c2, ih.2 fun k hk => ?_⟩
      obtain ⟨a, b⟩ := h (k + 1) (Nat.succ_le_succ hk)
      exact ⟨a, fun h => b (Nat.succ_lt_succ h)⟩

/-- **`lem:below-history` includes the last date**: a rectangle whose piece or epoch is replaced after its `V`-th event is still *in use* at the date directly after this event (`InUse.Ok` asks for at most `V` events since the birth, and not fewer than `V`).
`V = S` for a small piece, and `V = H ≥ E` on the outer level.  Here for the list of the events between the two dates. -/
theorem goodHist_last {P : Finset Pt} {X n : ℕ} {es p q s : List Ev} (h : GoodHist χ X n P es) (he : es = p ++ q ++ s) {a b xm xp : ℤ} {Pm V : ℕ}
    (h1 : 0 ≤ a ∧ a ≤ b ∧ b ≤ X) (h2 : 0 ≤ xm ∧ xm ≤ xp ∧ xp ≤ n) (hV : 1 ≤ V) (last : inBox a b xm xp q = V) {η : Term} (hη : η ∈ terms (runEv P p) a b Pm V xm xp) :
    η.Good (runEv P p) a b V χ (runEv P (p ++ q)) :=
  h p q s he a b xm xp Pm V h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 hV last.le η hη

end RangeLIS.PaperText.Below
