import RangeLIS.PaperText.FTimeFit
import RangeLIS.PaperText.FExamples

/-!
# The time theorems are about something: a history that satisfies all hypotheses, and a program for which they are false
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Shelf Frame)

/-! ### All conditions of `lem_replay_time_sizes` hold together -/

/-- Starts `0,…,511`, ends `512,…,1024`, with `R = 2`, `G = 8`, `S = 16`. -/
def exLow2 : LowData := ⟨1024, 1024, 0, 512, 1024, 16, 8, divide 2 16 1024 {0} 0, divide 2 16 1024 {0} 0⟩

theorem exLow2_ok : exLow2.Ok := by
  have p : PathOk 16 1024 0 (divide 2 16 1024 {0} 0) := divide_path (by norm_num) (by norm_num) (by simp) (by simp)
  exact ⟨by decide, by decide, by decide, by decide, p, p⟩

theorem exLow2_given : LowGiven exLow2 1024 (diag 1024) where
  ok := exLow2_ok
  low := by decide
  top := by decide
  high := by decide
  high' := by decide
  wide := by decide
  size := by decide
  one := diag_one 1024
  slots c hc := ⟨(mem_diag.1 hc).1, (mem_diag.1 hc).2.1⟩

theorem exEvents (t : ℕ) : (exWorld.events (fun _ => ()) t).length = t ∧ ∀ e ∈ exWorld.events (fun _ => ()) t, e.c = (1, 1) := by
  induction t with
  | zero => exact ⟨rfl, fun e h => absurd h List.not_mem_nil⟩
  | succ t ih =>
    refine ⟨by rw [World.events, List.length_append, ih.1]; rfl, fun e h => ?_⟩
    rcases List.mem_append.1 h with h | h
    · exact ih.2 e h
    · rw [List.mem_singleton.1 h]

/-- An epoch of `E = 32` events in the span, so with four dates of `Save` after its start, in which all high rectangles of the pieces are good for some random numbers: every hypothesis of
`lem_replay_time_sizes` holds. -/
theorem replay_time_conditions : Sizes 512 2 exLow2.G exLow2.S 32 64 ∧ exLow2.X ≤ 12 * (512 : ℕ) ∧ LowGiven exLow2 1024 (diag 1024) ∧ tr (diag 1024) 0 exLow2.X exLow2.x₁ exLow2.μ < 256 * 64 ∧
    ∃ χ : Omega (QQ 1 1024) (bits 1024), let es := exWorld.events (fun _ => ()) 32
      es.length = 32 ∧ OkRun (diag 1024) es ∧ exLow2.AllGood (num χ) (exLow2.start (num χ) (diag 1024)) es ∧ ∀ e ∈ es, (0 < e.c.1 ∧ e.c.1 ≤ exLow2.X) ∧ exLow2.fwd.inRange e := by
  obtain ⟨χ, h⟩ := low_good_exists 1 1024 1024 le_rfl (by norm_num) (by norm_num) exWorld exWorld_ok (fun _ => ()) 32 (by norm_num)
  refine ⟨⟨le_rfl, le_rfl, rfl, rfl, rfl, by decide⟩, by decide, exLow2_given, ?_, χ, (exEvents 32).1, (World.Ok.hist (adv := fun _ => ()) exWorld_ok 32).1, h [] _ rfl exLow2 exLow2_ok rfl rfl le_rfl le_rfl, fun e he => ?_⟩
  · refine (ch_le_card _ _).trans_lt ?_
    have : (btw (diag 1024) (0, 0) (1024, 512)).card ≤ (diag 1024).card := card_le_card fun c hc => (mem_btw.1 hc).1
    have h2 : (diag 1024).card = 1024 := by
      unfold diag; rw [card_image_of_injective _ fun i j h => (Prod.mk.inj h).1, Int.card_Icc]; rfl
    change (btw (diag 1024) (0, 0) (1024, 512)).card < _
    omega
  · rw [show e.c.1 = 1 from congrArg Prod.fst ((exEvents 32).2 e he)]
    refine ⟨by decide, ?_⟩
    change (0 : ℤ) < e.c.2 ∧ e.c.2 ≤ 1024
    rw [show e.c.2 = 1 from congrArg Prod.snd ((exEvents 32).2 e he)]; decide

/-! ### All conditions of `lem_route_time` hold together -/

/-- With fewer than `256V` points there is no high rectangle. -/
theorem no_high {P₀ : Finset Pt} {a b α β : ℤ} {Pm V : ℕ} (h : P₀.card < 256 * V) {η : Term} (hη : η ∈ terms P₀ a b Pm V α β) : η.isHigh = false := by
  by_contra c
  obtain ⟨α', β', -, -, -, hi⟩ := termsAux_high _ _ _ η hη (by simpa using c)
  obtain ⟨x, z, -, -, -, -, big, -⟩ := mem_highs.1 hi
  have k : ∀ x z, tr P₀ a b x z ≤ P₀.card := fun x z => (ch_le_card _ _).trans (card_le_card fun c hc => (mem_btw.1 hc).1)
  exact big ⟨(k _ _).trans_lt h, (k _ _).trans_lt h⟩

/-- So a route with few points is good for all random numbers. -/
theorem allGood_small {r Q : ℕ} (D : RouteData r) (χ : Fin Q → ℕ) : ∀ (es : List Ev) (st : RouteSt r), st.P.card + es.length < 256 * D.S → (∀ L, (st.birth L).card + es.length < 256 * D.S) → D.AllGood χ st es := by
  have good : ∀ (st : RouteSt r) P, (∀ L, (st.birth L).card < 256 * D.S) → D.GoodAt χ st P := fun st P h i L _ η hη hh => by
    rw [no_high (h L) hη] at hh; exact absurd hh (by simp)
  have app : ∀ (e : Ev) (P : Finset Pt), (e.app P).card ≤ P.card + 1 := fun e P => by
    unfold Ev.app; split_ifs
    · exact card_insert_le _ _
    · exact (card_erase_le).trans (Nat.le_succ _)
  intro es
  induction es with
  | nil => intro st _ h; exact good st _ h
  | cons e es ih =>
    intro st h1 h2
    rw [List.length_cons] at h1
    have h3 : ∀ L, (st.birth L).card < 256 * D.S := fun L => by have := h2 L; omega
    have := app e st.P
    refine ⟨good st _ h3, fun _ => good st _ h3, ih _ ?_ fun L => ?_⟩
    · unfold RouteData.step; split_ifs <;> (simp only; omega)
    · have := h2 L; rw [List.length_cons] at this
      unfold RouteData.step; split_ifs
      · simp only; split_ifs <;> omega
      · simp only; omega

theorem exRoute_ok : exRoute.Ok where
  size := by decide
  few := by decide
  range := by decide
  sources := sources_of (by decide) (by decide) (by decide)
  inside := by decide
  paths := by
    intro i
    fin_cases i
    · exact ⟨rfl, by decide, by decide, rfl⟩
    · exact ⟨rfl, by decide, by decide, rfl, by decide, by decide, rfl⟩

/-- The first source is a point itself, as a pivot is; the point `(3,3)` has the height of the second source `(0,3)`, as happens for turned pivots. -/
def exPts : Finset Pt := {(2, 1), (3, 3), (5, 2)}
/-- The point `(3,3)` disappears and appears, twice: the piece `(2,6]` is built again two times, since `S = 2`. -/
def exEvs : List Ev := [⟨(3, 3), false⟩, ⟨(3, 3), true⟩, ⟨(3, 3), false⟩, ⟨(3, 3), true⟩]
/-- The test: the second source has both pieces, the first one only the last. -/
def exOn (i : ℕ) (L : ℤ × ℤ) : Steps Bool := return decide (i = 1 ∨ L = (2, 6))

theorem exRoute_given : Given exRoute 6 1 [(0, 2), (2, 6)] exPts exOn where
  ok := exRoute_ok
  low := by decide
  high := by decide
  nodup := by decide
  pieces L := by
    constructor
    · intro h
      refine ⟨1, ?_⟩
      exact h
    · rintro ⟨i, h⟩
      fin_cases i
      · exact List.mem_cons_of_mem _ h
      · exact h
  size := by decide
  few c := by
    by_cases h : c ≤ 2
    · have : ¬ ((2 : ℤ) < c ∧ c ≤ 6) := by omega
      simp only [List.filter_cons, List.filter_nil, this]; split_ifs <;> simp_all
    · have : ¬ ((0 : ℤ) < c ∧ c ≤ 2) := by omega
      simp only [List.filter_cons, List.filter_nil, this]; split_ifs <;> simp_all
  order := by decide
  size' := by decide
  one := by unfold OneEach; decide
  slots := ⟨by decide, by decide, by decide, by decide⟩
  test i L hL := by
    refine ⟨?_, Nat.zero_le _⟩
    revert L; revert i; decide

theorem route_time_conditions (Q : ℕ) (χ : Fin Q → ℕ) : Given exRoute 6 1 [(0, 2), (2, 6)] exPts exOn ∧ exRoute.GoodAt χ (exRoute.start exPts) exPts ∧ OkRun exPts exEvs ∧
    exRoute.AllGood χ (exRoute.start exPts) exEvs ∧ (∀ e ∈ exEvs, e.c.1 ≤ exRoute.X ∧ exRoute.inRange e) ∧ (exRoute.run χ (exRoute.start exPts) exEvs).built (2, 6) = 2 := by
  have g := allGood_small exRoute χ exEvs (exRoute.start exPts) (by decide) (fun _ => by change exPts.card + 4 < 256 * 2; decide)
  exact ⟨exRoute_given, g.1, by simp only [exEvs, OkRun, Ev.Ok, OneEach]; decide, g, by decide, rfl⟩

/-- A pivot `(5,5)` in a grid with a point in every slot; for the route of the first legs it becomes the vertex `(1019,1019)`, and this is a turned point, too, of another point: `(6,6)`.  All conditions hold for both routes. -/
theorem exRow : Row 2 16 1024 0 1024 1024 [(5, 5)] ∧ Row 2 16 1024 (1024 - 1024) (1024 - 0) 1024 ([((5, 5) : Pt)].map (turnV 1024 1024)).reverse ∧ turnV 1024 1024 (5, 5) = turnPt 1024 1024 (6, 6) := by
  have h : Row 2 16 1024 0 1024 1024 [(5, 5)] := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, List.pairwise_singleton _ _, by simp, by simp⟩
  exact ⟨h, h.turned (Y := 1024) le_rfl (by norm_num), by decide⟩

/-! ### A mutant: a piece is built again at every event -/

section Mutant
variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν}

theorem fill_ge (a b : ℤ) : ∀ Z : List Pt, Z.length ≤ (Shelf.fill a b Z).cost
  | [] => Nat.zero_le _
  | z :: Z => by
    have := fill_ge a b Z
    simp only [Shelf.fill, cost_bind, cost_tick, List.length_cons]; omega

theorem rebuildT_ge (S : ℕ) (lo hi x : ℤ) : ∀ (ps : List (TPiece γ)) (ls : List (TLine ρ γ ν)), ∀ p ∈ ps, (p.a < x ∧ x ≤ p.b) ∧ S ≤ p.age → p.pts.list.val.length ≤ (rebuildT K S lo hi x ps ls).cost
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | q :: ps, ls, p, h, hp => by
    rcases List.mem_cons.1 h with rfl | h
    · simp only [rebuildT, cost_bind, cost_ite, ite_eq_left hp, makeT]
      have := fill_ge p.a p.b p.pts.list.val
      omega
    · have := rebuildT_ge S lo hi x ps ls p h hp
      simp only [rebuildT, cost_bind]; omega

theorem ticketsT_mem (z : Pt) (up : Bool) : ∀ (ps : List (TPiece γ)), ∀ p ∈ ps, p.a < z.1 ∧ z.1 ≤ p.b →
    (⟨p.a, p.b, (K.edit p.ver z up).val.1, p.age + 1, (p.pts.put z up).val⟩ : TPiece γ) ∈ (ticketsT K z up ps).val.1
  | [], _, h, _ => absurd h List.not_mem_nil
  | q :: ps, p, h, hp => by
    rcases List.mem_cons.1 h with rfl | h
    · simp only [ticketsT, val_bind, val_ite, ite_eq_left hp, val_pure]; exact List.mem_cons_self
    · have := ticketsT_mem z up ps p h hp
      simp only [ticketsT, val_bind, val_ite]
      split_ifs <;> exact List.mem_cons_of_mem _ this

/-- **The mutant is too slow.**  `eventT` with `1` in the place of `S` builds each piece again at each event in it.  Then *every* event takes at least as many steps as a piece with its slot has points, whatever
the small piece is.  A piece may have `S²` points (more than `S polylog n`), and this at each of any number of events, so a bound `u (S + g + Π_c)` with `u = Õ(1)`, as in `lem_route_time`, does not hold for it (this last step is said here, not proved):
the count of steps sees the rebuilds, and the rule "that has had `S` events since its birth" is needed. -/
theorem mutant_cost (lo hi : ℤ) (R : TRoute ρ γ ν) (z : Pt) (up : Bool) (hz : lo < z.2 ∧ z.2 ≤ hi) (p : TPiece γ) (hp : p ∈ R.pieces) (hx : p.a < z.1 ∧ z.1 ≤ p.b) :
    (p.pts.put z up).val.list.val.length ≤ (eventT K 1 lo hi R z up).cost := by
  have h := rebuildT_ge (K := K) 1 lo hi z.1 (ticketsT K z up R.pieces).val.1 (passesT K z.1 (ticketsT K z up R.pieces).val.2 R.lines).val.1 _ (ticketsT_mem z up R.pieces p hp hx)
    ⟨hx, Nat.le_add_left _ _⟩
  simp only [eventT, cost_ite, ite_eq_left hz, cost_bind]
  simp only at h
  omega

end Mutant

end RangeLIS.PaperText.Below
