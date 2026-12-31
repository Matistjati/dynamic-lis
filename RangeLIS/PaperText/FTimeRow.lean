import RangeLIS.PaperText.FTimeSide
import RangeLIS.BelowHalf.FinalDefs

/-!
# One route with its sources: birth, one event, reading

`RowAt`: the program state belongs to the route after the events `es` since its birth, with the account `φ`.  `rowAt_birth`, `rowAt_event`, `rowAt_read` are the three sentences of `lem:route` for one step at a time, so that
several structures can be put together.  `lem_route_time_tiling`: the same for a whole sequence.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Start)
open RangeLIS.BelowHalf.Piece (PieceInv PieceGood pieceOps innerK pieceGood)
open RangeLIS.BelowHalf.Piece (Inst Geo Name)
open RangeLIS.BelowHalf.Frame (ShortI LegI)
open DynLIS.CubeOuter (lg Price)

/-! The types of the library's small piece and of what is stored. -/

abbrev PInv := PieceInv (Inst ShortI LegI) (Geo ShortI LegI) (BelowHalf.Piece.Ticket ShortI LegI) Name
abbrev VerT := BelowHalf.Route.OfPiece.Ver (Inst ShortI LegI) (Geo ShortI LegI) Twin
abbrev TktT := BelowHalf.Route.OfPiece.Tkt (Inst ShortI LegI) (Geo ShortI LegI) Twin (BelowHalf.Piece.Ticket ShortI LegI)
abbrev NmT := BelowHalf.Route.OfPiece.Nm Name

variable {Q R S n : ℕ} {χ : Fin Q → ℕ} {lo hi X : ℤ} {vs : List Pt} {P : Finset Pt} {es : List Ev} {e : Ev} {φ : ℕ} {Pr : Price} {V : PInv}

/-- The state `T` belongs to the route with the sources `vs`, born at the points `P`, after the events `es`.  `φ` is the account: `9κS` for each event of each piece since it was last built. -/
def RowAt (V : PInv) (Pr : Price) (χ : Fin Q → ℕ) (R S n : ℕ) (lo hi X : ℤ) (vs : List Pt) (P : Finset Pt) (es : List Ev) (T : TRoute Twin VerT NmT) (φ : ℕ) : Prop :=
  ∃ A Ps, Divided R S X (slotsOf vs) A Ps ∧ let D := rowD R S lo hi X vs
    RouteSim D (invT V n S χ) n Ps (D.run χ (D.start P) es) T ∧ φ = 9 * kitPrice Pr n Q * S * ages Ps (D.run χ (D.start P) es).age

/-- **Birth**: `Õ(m + R³S)`. -/
theorem rowAt_birth (hV : PieceGood (pieceOps innerK) V Pr) (h : Row R S n lo hi X vs) (hP : OneEach P) (hs : ∀ c ∈ P, 0 ≤ c.1 ∧ c.1 ≤ n)
    (g : (rowD R S lo hi X vs).GoodAt χ ((rowD R S lo hi X vs).start P) P) : let q := sideT (kitT n S χ) (staticT n) R S lo hi X vs ((rowD R S lo hi X vs).points P)
    RowAt V Pr χ R S n lo hi X vs P [] q.val 0 ∧ q.cost ≤ 60 * kitPrice Pr n Q * (((rowD R S lo hi X vs).points P).length + 15 * R ^ 3 * S) + 2010 * R ^ 4 := by
  intro q
  obtain ⟨A, Ps, d, q1, q2⟩ := sideT_spec (kitT n S χ) (staticT n) h ((rowD R S lo hi X vs).points P)
  obtain ⟨H, len, -⟩ := h.given d hP hs
  have G := kitT_good hV H.ok.size H.size' χ
  have hκ : 2 * lg n + 3 ≤ kitPrice Pr n Q := Nat.le_add_left _ _
  have hc := covers (n := n) H.ok (fun L hL => (H.pieces L).1 hL) χ
  have hW := staticT_good (κ := kitPrice Pr n Q) V S χ H.ok H.one H.low H.high H.slots (by unfold kitPrice; omega)
  have ht : Knows (rowD R S lo hi X vs) Ps (kitPrice Pr n Q) (onT A (vs.map Prod.fst).toArray) := fun i L hL => (H.test i L hL).imp id (·.trans (by omega))
  obtain ⟨b1, b2⟩ := buildT_spec H.toPlan H.order G hκ hc H.one g hW ht
  have a0 : ages Ps ((rowD R S lo hi X vs).start P).age = 0 := by unfold ages RouteData.start; simp
  refine ⟨⟨A, Ps, d, ?_, ?_⟩, ?_⟩
  · rw [show q.val = _ from q1]; exact b1
  · change 0 = _ * ages Ps ((rowD R S lo hi X vs).start P).age
    rw [a0, Nat.mul_zero]
  · refine (show q.cost ≤ _ from q2).trans (Nat.add_le_add_right (b2.trans ?_) _)
    unfold birthPrice
    have R3 : 1 ≤ R ^ 3 := Nat.one_le_pow _ _ h.one
    have : (Ps.length + 1) * S ≤ 15 * R ^ 3 * S := Nat.mul_le_mul_right _ (by omega)
    calc 20 * kitPrice Pr n Q * (2 + 1) * _ = 60 * kitPrice Pr n Q * (((rowD R S lo hi X vs).points P).length + (Ps.length + 1) * S) := by
          rw [show 20 * kitPrice Pr n Q * (2 + 1) = 60 * kitPrice Pr n Q by ring]; rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem allGood_front {r : ℕ} {D : RouteData r} {l : List Ev} : ∀ {es : List Ev} {st : RouteSt r}, D.AllGood χ st (es ++ l) → D.AllGood χ st es
  | [], _, h => allGood_head h
  | _ :: _, _, h => ⟨h.1, h.2.1, allGood_front h.2.2⟩

/-- **One event**: `Õ(S + R³ + R⁴)` with the account, and nothing if the event is outside of the range. -/
theorem rowAt_event (hV : PieceGood (pieceOps innerK) V Pr) (h : Row R S n lo hi X vs) (hP : OneEach P) (hs : ∀ c ∈ P, 0 ≤ c.1 ∧ c.1 ≤ n)
    (ok : OkRun P (es ++ [e])) (good : (rowD R S lo hi X vs).AllGood χ ((rowD R S lo hi X vs).start P) (es ++ [e])) (hX : e.c.1 ≤ X) {T : TRoute Twin VerT NmT}
    (hT : RowAt V Pr χ R S n lo hi X vs P es T φ) : let q := eventT (kitT n S χ) S lo hi T e.c e.ins
    ∃ φ', RowAt V Pr χ R S n lo hi X vs P (es ++ [e]) q.val.1 φ' ∧ q.cost + φ' ≤ φ + if lo < e.c.2 ∧ e.c.2 ≤ hi then 60 * kitPrice Pr n Q * (S + 28 * R ^ 4) else 0 := by
  intro q
  obtain ⟨A, Ps, d, a1, rfl⟩ := hT
  obtain ⟨H, len, few⟩ := h.given d hP hs
  have G := kitT_good hV H.ok.size H.size' χ
  have hκ : 2 * lg n + 3 ≤ kitPrice Pr n Q := Nat.le_add_left _ _
  have hc := covers (n := n) H.ok (fun L hL => (H.pieces L).1 hL) χ
  obtain ⟨ok1, ok2⟩ := okRun_append.1 ok
  have I := RouteData.run_inv H.ok (RouteData.start_inv (D := rowD R S lo hi X vs) H.ok H.one) ok1 (allGood_front good)
  have g := RouteData.allGood_append good
  have hR := RouteData.run_P (D := rowD R S lo hi X vs) (χ := χ) es ((rowD R S lo hi X vs).start P)
  obtain ⟨b1, -, -, b4⟩ := eventT_spec H.toPlan G hκ hc I (by rw [hR]; exact ok2.1) hX g.2.1 (by have := allGood_head g.2.2; rw [RouteData.step_P] at this; exact this) a1
  have er : (rowD R S lo hi X vs).run χ ((rowD R S lo hi X vs).start P) (es ++ [e]) = (rowD R S lo hi X vs).step χ ((rowD R S lo hi X vs).run χ ((rowD R S lo hi X vs).start P) es) e := by
    unfold RouteData.run; rw [List.foldl_append]; rfl
  refine ⟨_, ⟨A, Ps, d, by rw [er]; exact b1, rfl⟩, ?_⟩
  rw [er]
  split_ifs with hr
  swap
  · have hq : q = pure (T, [], []) := by simp only [q, eventT]; exact ite_eq_right hr
    have hs : ((rowD R S lo hi X vs).step χ ((rowD R S lo hi X vs).run χ ((rowD R S lo hi X vs).start P) es) e).age = ((rowD R S lo hi X vs).run χ ((rowD R S lo hi X vs).start P) es).age := by
      have hr' : ¬ (rowD R S lo hi X vs).inRange e := hr
      unfold RouteData.step; rw [ite_eq_right hr']
    rw [hq, hs]; exact le_of_eq (Nat.zero_add _)
  refine le_trans b4 (Nat.add_le_add_left ?_ _)
  unfold eventPrice
  rw [show 20 * kitPrice Pr n Q * (2 + 1) = 60 * kitPrice Pr n Q by ring]
  refine Nat.mul_le_mul_left _ ?_
  have := few e.c.1
  have R34 : R ^ 3 ≤ R ^ 4 := Nat.pow_le_pow_right h.one (by norm_num)
  change S + Ps.length + _ ≤ _
  omega

/-- **Reading**: `Õ(1)`, and right. -/
theorem rowAt_read (hV : PieceGood (pieceOps innerK) V Pr) (h : Row R S n lo hi X vs) {T : TRoute Twin VerT NmT} (hT : RowAt V Pr χ R S n lo hi X vs P es T φ) :
    List.Forall₂ (fun v l => l.src = v ∧ ∀ z, v.2 ≤ z → z ≤ hi → ((kitT n S χ).rd l.out z).val = ch (runEv P es) v (X, z) ∧ ((kitT n S χ).rd l.out z).cost ≤ kitPrice Pr n Q) vs T.lines := by
  obtain ⟨A, Ps, -, ⟨ws, -, a1⟩, -⟩ := hT
  have G := kitT_good hV h.scale h.size χ
  have len := a1.length_eq
  rw [show (nums vs.length).length = vs.length from List.length_finRange] at len
  refine List.forall₂_iff_get.2 ⟨len, fun i h1 h2 => ?_⟩
  have := (List.forall₂_iff_get.1 a1).2 i (by rw [show (nums vs.length).length = vs.length from List.length_finRange]; exact h1) h2
  simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk] at this ⊢
  refine ⟨this.src, fun z z1 z2 => ?_⟩
  obtain ⟨r1, r2⟩ := G.rd this.out z1 z2
  rw [RouteData.run_P] at r1
  exact ⟨r1, r2⟩

/-- A sequence of events. -/
theorem rowAt_run (hV : PieceGood (pieceOps innerK) V Pr) (h : Row R S n lo hi X vs) (hP : OneEach P) (hs : ∀ c ∈ P, 0 ≤ c.1 ∧ c.1 ≤ n) : ∀ {es' es : List Ev} {φ : ℕ} {T : TRoute Twin VerT NmT}, OkRun P (es ++ es') →
    (rowD R S lo hi X vs).AllGood χ ((rowD R S lo hi X vs).start P) (es ++ es') → (∀ e ∈ es', e.c.1 ≤ X) → RowAt V Pr χ R S n lo hi X vs P es T φ → let q := runT (kitT n S χ) S lo hi T es'
    ∃ φ', RowAt V Pr χ R S n lo hi X vs P (es ++ es') q.val φ' ∧ q.cost + φ' ≤ φ + 1 + (es'.map fun e => (if lo < e.c.2 ∧ e.c.2 ≤ hi then 60 * kitPrice Pr n Q * (S + 28 * R ^ 4) else 0) + 1).sum
  | [], es, φ, T, _, _, _, hT => ⟨φ, by rw [List.append_nil]; exact hT, by simp [runT]; omega⟩
  | e :: es', es, φ, T, ok, good, hX, hT => by
    have c : es ++ e :: es' = (es ++ [e]) ++ es' := by simp
    rw [c] at ok good ⊢
    obtain ⟨φ₁, a1, a2⟩ := rowAt_event hV h hP hs (okRun_append.1 ok).1 (allGood_front good) (hX e List.mem_cons_self) hT
    obtain ⟨φ₂, b1, b2⟩ := rowAt_run hV h hP hs ok good (fun e he => hX e (List.mem_cons_of_mem _ he)) a1
    intro q
    have ev : q.val = (runT (kitT n S χ) S lo hi (eventT (kitT n S χ) S lo hi T e.c e.ins).val.1 es').val := by simp only [q, runT, val_bind]
    have ec : q.cost = 1 + ((eventT (kitT n S χ) S lo hi T e.c e.ins).cost + (runT (kitT n S χ) S lo hi (eventT (kitT n S χ) S lo hi T e.c e.ins).val.1 es').cost) := by simp only [q, runT, cost_bind, cost_tick]
    refine ⟨φ₂, by rw [ev]; exact b1, ?_⟩
    rw [ec, List.map_cons, List.sum_cons]
    omega

end RangeLIS.PaperText.Below
