import RangeLIS.PaperText.FTimeOn

/-!
# What an event of a route returns
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave)
open RangeLIS.BelowHalf.Piece (pieceGood)
open DynLIS.CubeOuter (lg)
open RouteData (meets)

/-- `lem:route`, last sentence: "The event also returns its tickets, with their pieces, and for each source the interval on which its profile at `X` changes, with the sign."
`w.2.1` are the intervals with their signs (`Wave.at` is `±1` on the interval and `0` elsewhere), `w.2.2` the tickets.  Difference: of the tickets only the pieces are stated here.  What a ticket does when it is applied
is `ticketsT_spec` with `Moved` (`FTimeEvent.lean`, `FTimeAgain.lean`), and `lem_replay_time` uses that.  Input as in `lem_route_time`. -/
theorem lem_route_time_event {Q : ℕ} {χ : Fin Q → ℕ} {r : ℕ} {D : RouteData r} {n c₀ : ℕ} {Ps : List (ℤ × ℤ)} {P : Finset Pt} {on : ℕ → ℤ × ℤ → Steps Bool}
    (H : Given D n c₀ Ps P on) {es : List Ev} {e : Ev} (ok : OkRun P (es ++ [e])) (good : D.AllGood χ (D.start P) (es ++ [e])) (hX : ∀ e' ∈ es ++ [e], e'.c.1 ≤ D.X) (hr : D.inRange e) :
    let R := (runT (kitT n D.S χ) D.S D.xm D.xp (birthT n χ D Ps on (D.points P)).val es).val
    let w := (eventT (kitT n D.S χ) D.S D.xm D.xp R e.c e.ins).val
    (∀ i : Fin r, ∃ v, w.2.1[(i : ℕ)]? = some v ∧ ∀ z, (D.v i).2 ≤ z → z ≤ D.xp →
      (ch (runEv P (es ++ [e])) (D.v i) (D.X, z) : ℤ) = ch (runEv P es) (D.v i) (D.X, z) + v.at z) ∧
    w.2.2.map (fun t => (t.a, t.b)) = Ps.filter fun L => meets e L := by
  intro R w
  obtain ⟨Pr, V, hV⟩ := pieceGood
  have G := kitT_good hV H.ok.size H.size' χ
  have hκ : 2 * lg n + 3 ≤ kitPrice Pr n Q := Nat.le_add_left _ _
  have hc := covers (n := n) H.ok (fun L hL => (H.pieces L).1 hL) χ
  have hW := staticT_good (κ := kitPrice Pr n Q) V D.S χ H.ok H.one H.low H.high H.slots (by unfold kitPrice; omega)
  have ht : Knows D Ps (kitPrice Pr n Q) on := fun i L hL => (H.test i L hL).imp id (·.trans (by omega))
  obtain ⟨b1, -⟩ := buildT_spec H.toPlan H.order G hκ hc H.one (allGood_head good) hW ht
  obtain ⟨ok1, ok2⟩ := okRun_append.1 ok
  have good1 : D.AllGood χ (D.start P) es := by
    have : ∀ {es : List Ev} {st : RouteSt r}, D.AllGood χ st (es ++ [e]) → D.AllGood χ st es := by
      intro es
      induction es with
      | nil => intro st h; exact h.1
      | cons a es ih => intro st h; exact ⟨h.1, h.2.1, ih h.2.2⟩
    exact this good
  have I0 := RouteData.start_inv (D := D) H.ok H.one
  obtain ⟨q1, -⟩ := runT_spec H.toPlan G hκ hc I0 ok1 good1 (fun e' h => hX e' (List.mem_append_left _ h)) b1
  have I := RouteData.run_inv H.ok I0 ok1 good1
  have g := RouteData.allGood_append good
  have hP := RouteData.run_P (D := D) (χ := χ) es (D.start P)
  obtain ⟨-, a2, a3, -⟩ := eventT_spec H.toPlan G hκ hc I (by rw [hP]; exact ok2.1) (hX e (by simp)) g.2.1
    (by have := allGood_head g.2.2; rw [RouteData.step_P] at this; exact this) q1
  refine ⟨fun i => ?_, a3 hr⟩
  have hl := a2 hr
  have li : (i : ℕ) < (nums r).length := by rw [List.length_finRange]; exact i.2
  have lj := hl.length_eq ▸ li
  have := (List.forall₂_iff_get.1 hl).2 i li lj
  refine ⟨_, List.getElem?_eq_getElem lj, fun z z1 z2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta] at this
  have := this z z1 z2
  rw [hP] at this
  rw [runEv_append]
  exact this

end RangeLIS.PaperText.Below
