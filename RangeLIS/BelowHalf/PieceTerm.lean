module

public import RangeLIS.BelowHalf.PieceLayerRun

/-!
# Part 7: one name in one term: installation, weights, reading

A short term is one cell (`short_make`, `short_ask`, `short_turn`). For a high term every layer is treated by `PieceLayerRun.lean` (`high_make`, `high_weight`), and the answers are
put together by `bestOf_does` (`high_ask`). The repair of a high term, and the contract, are in `PieceTermMain.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open Ord (PMat IsProd)
open Meet (Shape Mat Rising Wins Edit)
open DynLIS.CubeOuter (Price)
open DynLIS.CubeBlock.K3

variable {σs σl : Type} {K : Inner σs σl} {q : Spot} {I : Ink} {W : Inputs} {t : Term} {G₀ G G' : TermGeo σs σl} {κ₀ κ : ℕ} {Z₀ Z Z' : List Point} {i : ℤ}
  {b V V' : ℤ → ℤ} {Q P : Price} {T : Tree} {Ls : Array (Option LayerSt)} {Ms : List (List Point)}

/-! ### Short terms -/

section Short

variable (hP : CellGood Q P) (H : (ctxS K q I t G₀ T).Good q.n κ₀ κ (W.on q t) (q.matS Z₀ t) W.lo (max t.v)) (hq : q.x₀ ≤ q.x₁) (ht : q.Takes t) (h1 : q.n0 ≤ i) (h2 : i ≤ q.n1)
include hP H hq ht h1 h2

omit hP H hq h1 h2 in
theorem inS : (ctxS K q I t G₀ T).In q.n (max t.v) := by
  have h1 := ht.low
  have h2 := ht.top
  have h3 := ht.right
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [ctxS, Spot.frame] <;> omega

theorem short_make (hi : W.lo i ≤ t.h) (c : ℤ) : let r := Cell.make (ctxS K q I t G₀ T) i c
    r.cost ≤ P.unit q.n κ ∧ ∃ C, r.val = some C ∧ ∃ V, CellAt (ctxS K q I t G₀ T) q.n (Q.unit q.n κ) (max t.v) ((W.on q t).ok i) (q.matS Z₀ t) (fun z => W.F i z - c) V C := by
  obtain ⟨a1, a2⟩ := cellAt_make hP H (inS ht) h1 h2 c
  refine ⟨a1, ?_⟩
  generalize (Cell.make (ctxS K q I t G₀ T) i c).val = o at a2
  cases o with
  | some C => exact ⟨C, rfl, a2⟩
  | none =>
    have s1 := ht.site
    have s2 := ht.mark
    have s3 := ht.right
    exact absurd ⟨⟨⟨h1, h2⟩, ⟨s1, le_rfl⟩, hi⟩, (okS (Z := Z₀) hq).2 ⟨⟨⟨by omega, le_rfl⟩, by omega, le_rfl⟩, by omega⟩⟩ (a2 t.h t.w)

/-- The cell has exactly the pairs of the term. -/
theorem short_shape {C : Cell} (A : CellAt (ctxS K q I t G₀ T) q.n (Q.unit q.n κ) (max t.v) ((W.on q t).ok i) (q.matS Z t) b V C) :
    (∀ z x, (C.shape (ctxS K q I t G₀ T) (max t.v)).Feas z x ↔ (t.shape (W.lo i)).Feas z x) ∧
      ∀ x, (C.shape (ctxS K q I t G₀ T) (max t.v)).Col x ↔ (t.shape (W.lo i)).Col x := by
  have hr : Rows (ctxS K q I t G₀ T) (q.matS Z t) (max t.v) := H.fam.okM
  have e := fun z x => (A.feas hr (z := z) (x := x)).trans (feas_term hq h1 h2).symm
  refine ⟨e, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨z, f, -⟩ := A.top.hit x h
    exact (shape_term ht _).first ((e z x).1 f)
  · have h' : max t.v (max (W.lo i) t.l) ≤ x ∧ x < t.w + 1 := h
    have := ht.site
    by_cases c : W.lo i ≤ t.h
    · exact A.shape_good.first ((e (max (W.lo i) t.l) x).2 ⟨⟨le_rfl, by change _ < t.h + 1; omega⟩, h'⟩)
    · -- the name has no site here, but the cell has one
      obtain ⟨h3, -⟩ := (A.1 C.s.lo).2 ⟨le_rfl, A.2.good.2.1⟩
      have : (t.l ≤ C.s.lo ∧ C.s.lo ≤ t.h) ∧ W.lo i ≤ C.s.lo := h3.2
      omega

theorem short_top {C : Cell} {U : ℤ → ℤ} (A : CellAt (ctxS K q I t G₀ T) q.n (Q.unit q.n κ) (max t.v) ((W.on q t).ok i) (q.matS Z t) b U C) (hV : Meet.Top (t.shape (W.lo i)) b (q.H Z) V)
    {x : ℤ} (hx : (t.shape (W.lo i)).Col x) : V x = U x := by
  obtain ⟨e, c⟩ := short_shape hP H hq ht h1 h2 A
  obtain ⟨z, f, h⟩ := hV.hit x hx
  obtain ⟨z', f', h'⟩ := A.top.hit x ((c x).2 hx)
  have a := A.top.le z x ((e z x).2 f)
  have b := hV.le z' x ((e z' x).1 f')
  have s1 : (q.matS Z t).val z x = q.H Z z x := rfl
  have s2 : (q.matS Z t).val z' x = q.H Z z' x := rfl
  omega

theorem short_ask {C : Cell} {U : ℤ → ℤ} (A : CellAt (ctxS K q I t G₀ T) q.n (Q.unit q.n κ) (max t.v) ((W.on q t).ok i) (q.matS Z t) b U C) (hE : MatReads (G.eyeS K q) κ (q.matS Z t))
    (hV : Meet.Top (t.shape (W.lo i)) b (q.H Z) V) {x : ℤ} (hx : (t.shape (W.lo i)).Col x) : let r := C.ask (ctxS K q I t G₀ T) (G.eyeS K q) x
    r.cost ≤ P.unit q.n κ ∧ ∃ l g, some r.val = some (V x, l, g) ∧ IsLeast {z | Wins (t.shape (W.lo i)) b (q.H Z) V z x} l ∧ IsGreatest {z | Wins (t.shape (W.lo i)) b (q.H Z) V z x} g := by
  obtain ⟨e, c⟩ := short_shape hP H hq ht h1 h2 A
  obtain ⟨a1, a2, a3, a4⟩ := cellAt_ask (N := q.matS Z t) hP H (inS ht) rfl A hE ((c x).2 hx)
  have ev := short_top hP H hq ht h1 h2 A hV hx
  have es : {z | Wins (C.shape (ctxS K q I t G₀ T) (max t.v)) b (q.matS Z t).val U z x} = {z | Wins (t.shape (W.lo i)) b (q.H Z) V z x} := by
    ext z
    refine and_congr (e z x) ?_
    rw [ev]; exact Iff.rfl
  rw [es] at a3 a4
  exact ⟨a1, _, _, by rw [ev, ← a2], a3, a4⟩

theorem short_turn {C : Cell} {U : ℤ → ℤ} (A : CellAt (ctxS K q I t G₀ T) q.n (Q.unit q.n κ) (max t.v) ((W.on q t).ok i) (q.matS Z t) b U C) (hE : MatReads (G.eyeS K q) κ (q.matS Z t))
    (hZ' : Sorted Z') (hE' : MatReads (G'.eyeS K q) κ (q.matS Z' t)) {up : Bool} {D : Mask} (hD : Turn q κ up D (q.matS Z t) (q.matS Z' t)) :
    let r := C.matrix (ctxS K q I t G₀ T) (G.eyeS K q) (G'.eyeS K q) up D
    r.cost ≤ P.unit q.n κ ∧ (∃ U', CellAt (ctxS K q I t G₀ T) q.n (Q.unit q.n κ) (max t.v) ((W.on q t).ok i) (q.matS Z' t) b U' r.val.1) ∧
      ∀ V V', Meet.Top (t.shape (W.lo i)) b (q.H Z) V → Meet.Top (t.shape (W.lo i)) b (q.H Z') V' →
        (r.val.2.1 ≤ r.val.2.2 → (t.shape (W.lo i)).Col r.val.2.1 ∧ (t.shape (W.lo i)).Col r.val.2.2) ∧ ∀ x, (t.shape (W.lo i)).Col x → V' x = bent up r.val.2 V x := by
  obtain ⟨S, hS, hT⟩ := hD
  obtain ⟨a1, a2, a3⟩ := cellAt_turn (N := q.matS Z t) (N' := q.matS Z' t) hP H (inS ht) rfl A hE up rfl (incS hZ') hE' hS hT
  refine ⟨a1, ⟨_, a2⟩, fun V V' hV hV' => ⟨fun h => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨-, c⟩ := short_shape hP H hq ht h1 h2 A
    have b3 := a3 h
    exact ⟨(c _).1 (A.col_iff.2 ⟨b3.1, h.trans b3.2⟩), (c _).1 (A.col_iff.2 ⟨b3.1.trans h, b3.2⟩)⟩
  · rw [short_top hP H hq ht h1 h2 a2 hV' hx]
    unfold bent
    rw [short_top hP H hq ht h1 h2 A hV hx]

end Short

/-! ### High terms -/

theorem fixed_high (h : ∀ k, match Ls.getD k none with
    | none => Ms.getD k [] = []
    | some L => L.ps.toList = Ms.getD k [] ∧ LayerFixed K q I W t G₀ κ₀ κ Z₀ k L) {k : ℕ} {L : LayerSt} (e : Ls.getD k none = some L) :
    L.ps.toList = Ms.getD k [] ∧ LayerFixed K q I W t G₀ κ₀ κ Z₀ k L := by have := h k; rw [e] at this; exact this

theorem lt_size {k : ℕ} {L : LayerSt} (e : Ls.getD k none = some L) : k < Ls.size := by
  by_contra h
  rw [Array.getD, dif_neg h] at e; cases e

theorem laid (hs : Ls.size = Ms.length) (h : ∀ k, match Ls.getD k none with
    | none => Ms.getD k [] = []
    | some L => L.ps.toList = Ms.getD k [] ∧ LayerFixed K q I W t G₀ κ₀ κ Z₀ k L) : Laid q Ls Ms := by
  refine ⟨hs, fun k => ?_⟩
  have := h k
  cases e : Ls.getD k none with
  | none => rw [e] at this; exact this
  | some L => rw [e] at this; exact ⟨this.1, this.2.marks⟩

/-- The state of a high term. -/
def HighAt (K : Inner σs σl) (q : Spot) (I : Ink) (W : Inputs) (t : Term) (G₀ : TermGeo σs σl) (Q : ℕ) (Z : List Point) (i : ℤ) (b : ℤ → ℤ) (Ls : Array (Option LayerSt))
    (Cs : Array (Option (Cell × Cell))) : Prop :=
  ∀ k L, Ls.getD k none = some L → match Cs.getD k none with
    | some C => ∃ U V, LayerAt K q I W t G₀ Q Z i b k L C U V
    | none => NoWay q W t Z L.ps i

section High

variable (hP : CellGood Q P) (ht : q.Takes t) (hf : ∀ k L, Ls.getD k none = some L → LayerFixed K q I W t G₀ κ₀ κ Z₀ k L)
include hP ht hf

theorem high_make (h1 : q.n0 ≤ i) (h2 : i ≤ q.n1) (c : ℤ) : let r := each Ls.size fun k => makeLayer K q I t G₀ i c k (Ls.getD k none)
    r.cost ≤ Ls.size * (2 * P.unit q.n κ + 2) + Ls.size + 2 ∧ HighAt K q I W t G₀ (Q.unit q.n κ) Z₀ i (fun z => W.F i z - c) Ls r.val := by
  refine ⟨cost_each _ fun k _ => ?_, fun k L e => ?_⟩
  · cases e : Ls.getD k none with
    | none => simp [makeLayer]
    | some L => have := (makeLayer_does hP (hf k L e) ht h1 h2 c).1; omega
  · rw [each_getD _ (lt_size e), e]
    exact (makeLayer_does hP (hf k L e) ht h1 h2 c).2

variable {Cs : Array (Option (Cell × Cell))} (A : HighAt K q I W t G₀ (Q.unit q.n κ) Z i b Ls Cs)
  (hE : ∀ k L, Ls.getD k none = some L → MatReads (G.eyeA K q k) κ (q.matA Z t L.ps) ∧ MatReads (G.eyeB K q k) κ (q.matB Z t L.ps))
include A hE

theorem high_weight (up : Bool) (c d : ℤ) : let r := each Ls.size fun k => weightLayer K q I t G₀ G up c d k (Ls.getD k none) (Cs.getD k none)
    r.cost ≤ Ls.size * (2 * P.unit q.n κ + 2) + Ls.size + 2 ∧ HighAt K q I W t G₀ (Q.unit q.n κ) Z i (shifted up c d b) Ls r.val := by
  refine ⟨cost_each _ fun k _ => ?_, fun k L e => ?_⟩
  · cases e : Ls.getD k none with
    | none => simp [weightLayer]
    | some L =>
      have a := A k L e
      cases e' : Cs.getD k none with
      | none => simp [weightLayer]
      | some C =>
        rw [e'] at a
        obtain ⟨U, V, a⟩ := a
        have := (weightLayer_does hP (hf k L e) ht a (hE k L e).1 (hE k L e).2 up c d).1; omega
  · rw [each_getD _ (lt_size e), e]
    have a := A k L e
    cases e' : Cs.getD k none with
    | none => rw [e'] at a; exact a
    | some C =>
      rw [e'] at a
      obtain ⟨U, V, a⟩ := a
      obtain ⟨C', U', V', h, a'⟩ := (weightLayer_does hP (hf k L e) ht a (hE k L e).1 (hE k L e).2 up c d).2
      rw [h]; exact ⟨U', V', a'⟩

theorem high_ask {x : ℤ} (hx : x ≤ t.w) : let r := (do let l ← eachFrom (fun k => askLayer K q I t G₀ G x k (Ls.getD k none) (Cs.getD k none)) 0 Ls.size; bestOf l)
    r.cost ≤ Ls.size * (3 * P.unit q.n κ + 2) + Ls.size + 2 ∧ Sums (fun v z => ∃ k, ∃ w, Bids q W t Ls Z i k z x w ∧ v = b z + w) r.val := by
  have one : ∀ k, (askLayer K q I t G₀ G x k (Ls.getD k none) (Cs.getD k none)).cost ≤ 3 * P.unit q.n κ + 1 ∧
      Sums (fun v z => ∃ w, Bids q W t Ls Z i k z x w ∧ v = b z + w) (askLayer K q I t G₀ G x k (Ls.getD k none) (Cs.getD k none)).val := fun k => by
    cases e : Ls.getD k none with
    | none => exact ⟨by simp [askLayer], fun v z ⟨w, ⟨L, e', _⟩, _⟩ => by rw [e] at e'; cases e'⟩
    | some L =>
      have a := A k L e
      have bid : ∀ z w, Bids q W t Ls Z i k z x w ↔ Way q W t Z L.ps i z x w := fun z w =>
        ⟨fun ⟨L', e', h⟩ => by rw [e] at e'; cases e'; exact h, fun h => ⟨L, e, h⟩⟩
      cases e' : Cs.getD k none with
      | none =>
        rw [e'] at a
        exact ⟨by simp [askLayer], fun v z ⟨w, h, _⟩ => noWay_iff.1 a z x w ((bid z w).1 h)⟩
      | some C =>
        rw [e'] at a
        obtain ⟨U, V, a⟩ := a
        obtain ⟨c1, c2⟩ := askLayer_does hP (hf k L e) ht a (hE k L e).1 (hE k L e).2 hx
        exact ⟨c1, c2.congr fun v z => exists_congr fun w => and_congr_left fun _ => bid z w⟩
  have c := cost_eachFrom (fun k => askLayer K q I t G₀ G x k (Ls.getD k none) (Cs.getD k none)) (C := 3 * P.unit q.n κ + 1) Ls.size 0 fun k _ _ => (one k).1
  obtain ⟨d1, d2⟩ := bestOf_does (fun k v z => ∃ w, Bids q W t Ls Z i (0 + k) z x w ∧ v = b z + w)
    (fun k => (askLayer K q I t G₀ G x (0 + k) (Ls.getD (0 + k) none) (Cs.getD (0 + k) none)).val) (List.range Ls.size) fun k _ => (one (0 + k)).2
  rw [show 3 * P.unit q.n κ + 1 + 1 = 3 * P.unit q.n κ + 2 from rfl] at c
  simp only [val_bind, cost_bind, val_eachFrom]
  refine ⟨by rw [d2, List.length_range]; omega, d1.congr fun v z => ⟨?_, ?_⟩⟩
  · rintro ⟨k, w, h, e⟩
    obtain ⟨L, e', -⟩ := id h
    exact ⟨k, List.mem_range.2 (lt_size e'), w, by rw [Nat.zero_add]; exact h, e⟩
  · rintro ⟨k, -, w, h, e⟩; exact ⟨0 + k, w, h, e⟩

end High

end RangeLIS.BelowHalf.Piece
