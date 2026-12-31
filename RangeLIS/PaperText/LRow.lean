import RangeLIS.PaperText.FWholeOps

/-!
# The routes of the text with any small piece

`FTimeReal.lean`, `FTimeRow.lean` and `FTimePair.lean` put the library's small piece (`pieceOps innerK`) into the routes.  Here the same statements for **any** small piece `O` with the contract `PieceGood O V Pr`, that is `lem:piece`.
Nothing else is new: the programs (`sideT`, `eventT`, `twoT`, `twoEv`, `askTwo`) do not name a piece, and the proofs are those of these files.
`kitG O n S ws`: the small piece `O` with lazy stores, for pieces of size `S` and the random numbers `ws`.  `RowAt`: the state of one route.
-/

namespace RangeLIS.PaperText.Below.All
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Start)
open RangeLIS.BelowHalf.Piece (PieceInv PieceGood PieceOps)
open DynLIS.CubeOuter (lg Price)

/-! What is stored. -/

abbrev VerO (ι γ : Type) := BelowHalf.Route.OfPiece.Ver ι γ Twin
abbrev TktO (ι γ τ : Type) := BelowHalf.Route.OfPiece.Tkt ι γ Twin τ
abbrev NmO (ν : Type) := BelowHalf.Route.OfPiece.Nm ν

/-- The small piece `O` and the stores, for pieces of size `S` and the list `ws` of the random numbers. -/
def kitG {ι γ τ ν : Type} (O : PieceOps ι γ τ ν) (n S : ℕ) (ws : List ℕ) : Kit Twin (VerO ι γ) (TktO ι γ τ) (NmO ν) := BelowHalf.Route.OfPiece.kit O twinVecs n S ws
/-- `kitG` for the random numbers `χ` of the text.  A notation, not a program, as `kitT`. -/
scoped notation:max "kitO " O:max n:max S:max χ:max => kitG O n S (List.ofFn χ)

theorem kitO_good {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {Pr : Price} {V : PieceInv ι γ τ ν} (h : PieceGood O V Pr) {Q S n : ℕ} (hS : 1 ≤ S) (hn : S ≤ n) (χ : Fin Q → ℕ) :
    (kitO O n S χ).Good (invT V n S χ) (covT n S χ) n S (kitPrice Pr n Q) := by
  have := BelowHalf.Route.pieceKit _ V Pr twinVecs Twin.Is h n S (rootPrice.1.unit n 0) (List.ofFn χ) (twin_good n) hS hn
  rw [List.length_ofFn] at this
  exact this.mono (Nat.le_add_right _ _)

variable {Q R S n : ℕ} {χ : Fin Q → ℕ} {lo hi X : ℤ} {vs : List Pt} {P : Finset Pt} {es : List Ev} {e : Ev} {φ : ℕ} {Pr : Price} {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {V : PieceInv ι γ τ ν}

/-- The state `T` belongs to the route with the sources `vs`, born at the points `P`, after the events `es`.  `φ` is the account: `9κS` for each event of each piece since it was last built. -/
def RowAt (V : PieceInv ι γ τ ν) (Pr : Price) (χ : Fin Q → ℕ) (R S n : ℕ) (lo hi X : ℤ) (vs : List Pt) (P : Finset Pt) (es : List Ev) (T : TRoute Twin (VerO ι γ) (NmO ν)) (φ : ℕ) : Prop :=
  ∃ A Ps, Divided R S X (slotsOf vs) A Ps ∧ let D := rowD R S lo hi X vs
    RouteSim D (invT V n S χ) n Ps (D.run χ (D.start P) es) T ∧ φ = 9 * kitPrice Pr n Q * S * ages Ps (D.run χ (D.start P) es).age

/-- **Birth**: `Õ(m + R³S)`. -/
theorem rowAt_birth (hV : PieceGood O V Pr) (h : Row R S n lo hi X vs) (hP : OneEach P) (hs : ∀ c ∈ P, 0 ≤ c.1 ∧ c.1 ≤ n)
    (g : (rowD R S lo hi X vs).GoodAt χ ((rowD R S lo hi X vs).start P) P) : let q := sideT (kitO O n S χ) (staticT n) R S lo hi X vs ((rowD R S lo hi X vs).points P)
    RowAt V Pr χ R S n lo hi X vs P [] q.val 0 ∧ q.cost ≤ 60 * kitPrice Pr n Q * (((rowD R S lo hi X vs).points P).length + 15 * R ^ 3 * S) + 2010 * R ^ 4 := by
  intro q
  obtain ⟨A, Ps, d, q1, q2⟩ := sideT_spec (kitO O n S χ) (staticT n) h ((rowD R S lo hi X vs).points P)
  obtain ⟨H, len, -⟩ := h.given d hP hs
  have G := kitO_good hV H.ok.size H.size' χ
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

/-- **One event**: `Õ(S + R³ + R⁴)` with the account, and nothing if the event is outside of the range. -/
theorem rowAt_event (hV : PieceGood O V Pr) (h : Row R S n lo hi X vs) (hP : OneEach P) (hs : ∀ c ∈ P, 0 ≤ c.1 ∧ c.1 ≤ n)
    (ok : OkRun P (es ++ [e])) (good : (rowD R S lo hi X vs).AllGood χ ((rowD R S lo hi X vs).start P) (es ++ [e])) (hX : e.c.1 ≤ X) {T : TRoute Twin (VerO ι γ) (NmO ν)}
    (hT : RowAt V Pr χ R S n lo hi X vs P es T φ) : let q := eventT (kitO O n S χ) S lo hi T e.c e.ins
    ∃ φ', RowAt V Pr χ R S n lo hi X vs P (es ++ [e]) q.val.1 φ' ∧ q.cost + φ' ≤ φ + if lo < e.c.2 ∧ e.c.2 ≤ hi then 60 * kitPrice Pr n Q * (S + 28 * R ^ 4) else 0 := by
  intro q
  obtain ⟨A, Ps, d, a1, rfl⟩ := hT
  obtain ⟨H, len, few⟩ := h.given d hP hs
  have G := kitO_good hV H.ok.size H.size' χ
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
theorem rowAt_read (hV : PieceGood O V Pr) (h : Row R S n lo hi X vs) {T : TRoute Twin (VerO ι γ) (NmO ν)} (hT : RowAt V Pr χ R S n lo hi X vs P es T φ) :
    List.Forall₂ (fun v l => l.src = v ∧ ∀ z, v.2 ≤ z → z ≤ hi → ((kitO O n S χ).rd l.out z).val = ch (runEv P es) v (X, z) ∧ ((kitO O n S χ).rd l.out z).cost ≤ kitPrice Pr n Q) vs T.lines := by
  obtain ⟨A, Ps, -, ⟨ws, -, a1⟩, -⟩ := hT
  have G := kitO_good hV h.scale h.size χ
  have len := a1.length_eq
  rw [show (nums vs.length).length = vs.length from List.length_finRange] at len
  refine List.forall₂_iff_get.2 ⟨len, fun i h1 h2 => ?_⟩
  have := (List.forall₂_iff_get.1 a1).2 i (by rw [show (nums vs.length).length = vs.length from List.length_finRange]; exact h1) h2
  simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk] at this ⊢
  refine ⟨this.src, fun z z1 z2 => ?_⟩
  obtain ⟨r1, r2⟩ := G.rd this.out z1 z2
  rw [RouteData.run_P] at r1
  exact ⟨r1, r2⟩

end RangeLIS.PaperText.Below.All
