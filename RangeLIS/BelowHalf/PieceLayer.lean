module

public import RangeLIS.BelowHalf.PieceStage
public import RangeLIS.BelowHalf.CertCount

/-!
# Part 7: the layers of a term

The way of a site through a mark is an *offer* of the layer for the pair (site, terminal), as in `TieVote.lean`.

* `okS`, `okA`, `okB`, `incS`, `incA`, `incB`: the entries of the three matrices in numbers, and their increasing differences.
* `feas_term`, `shape_term`: the pairs of the term for one name.
* `honest`, **`sure`**: an offer is at most the score, and the certificate says that more than three quarters of the layers offer the score.
* **`layer_value`**: the second cell of a layer has the best offers; `layer_ends`: with the extreme sites.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open Ord (PMat IsProd gridMat)
open Meet (Shape Mat Rising Wins Edit Honest Sure)

variable {σs σl : Type} {K : Inner σs σl} {q : Spot} {I : Ink} {W : Inputs} {t : Term} {Z : List Point} {ps : Array Point} {i z x p : ℤ}

/-! ### The entries -/

theorem okS (hq : q.x₀ ≤ q.x₁) : (q.matS Z t).ok z x ↔ ((t.l ≤ z ∧ z ≤ t.h) ∧ t.v ≤ x ∧ x ≤ t.w) ∧ z ≤ x :=
  and_congr_right fun _ => ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩

theorem okA (hm : Marks q.x₀ q.x₁ 0 ((ps.size : ℤ) - 1) (mark ps)) : (q.matA Z t ps).ok z p ↔ ((t.l ≤ z ∧ z ≤ t.h) ∧ 0 ≤ p ∧ p ≤ (ps.size : ℤ) - 1) ∧ z ≤ (mark ps p).2 :=
  and_congr_right fun h => ⟨fun h => h.2, fun h' => ⟨(hm.col p h.2.1 h.2.2).1, h'⟩⟩

theorem okB (hm : Marks q.x₀ q.x₁ 0 ((ps.size : ℤ) - 1) (mark ps)) : (q.matB Z t ps).ok p x ↔ ((0 ≤ p ∧ p ≤ (ps.size : ℤ) - 1) ∧ t.v ≤ x ∧ x ≤ t.w) ∧ (mark ps p).2 ≤ x :=
  and_congr_right fun h => ⟨fun h => h.2, fun h' => ⟨(hm.col p h.1.1 h.1.2).2, h'⟩⟩

theorem incS (hZ : Sorted Z) : (q.matS Z t).Inc := Ord.gridMat_inc hZ (Ord.column_nw _ _) (Ord.column_nw _ _)

theorem incA (hZ : Sorted Z) (hm : Marks q.x₀ q.x₁ 0 ((ps.size : ℤ) - 1) (mark ps)) : (q.matA Z t ps).Inc := Ord.gridMat_inc hZ (Ord.column_nw _ _) hm.nw

theorem incB (hZ : Sorted Z) (hm : Marks q.x₀ q.x₁ 0 ((ps.size : ℤ) - 1) (mark ps)) : (q.matB Z t ps).Inc := Ord.gridMat_inc hZ hm.nw (Ord.column_nw _ _)

theorem shape_term (ht : q.Takes t) (lo : ℤ) : (t.shape lo).Good where
  mono s u _ _ h := by simp only [Term.shape]; omega
  full z h := by
    have h2 : z < t.h + 1 := h.2
    have := ht.right
    have := ht.mark
    simp only [Term.shape]; omega

theorem feas_term (hq : q.x₀ ≤ q.x₁) (h1 : q.n0 ≤ i) (h2 : i ≤ q.n1) : (t.shape (W.lo i)).Feas z x ↔ (W.on q t).ok i z ∧ (q.matS Z t).ok z x := by
  rw [okS hq]
  have e : (t.shape (W.lo i)).Feas z x ↔ (max (W.lo i) t.l ≤ z ∧ z < t.h + 1) ∧ max t.v z ≤ x ∧ x < t.w + 1 := Iff.rfl
  have e' : (W.on q t).ok i z ↔ (q.n0 ≤ i ∧ i ≤ q.n1) ∧ (t.l ≤ z ∧ z ≤ t.h) ∧ W.lo i ≤ z := Iff.rfl
  rw [e, e']
  omega

theorem rising_term (hq : q.x₀ ≤ q.x₁) (ht : q.Takes t) (hZ : Sorted Z) (h1 : q.n0 ≤ i) (h2 : i ≤ q.n1) : Rising (t.shape (W.lo i)) (q.H Z) :=
  rising_of_inc (incS (q := q) (t := t) hZ) (shape_term ht _) (fun _ _ f => ((feas_term hq h1 h2).1 f).2) rfl

/-! ### Offers -/

/-- The way of the site `z` through some mark to `x` has the score `w`. -/
def Way (q : Spot) (W : Inputs) (t : Term) (Z : List Point) (ps : Array Point) (i z x w : ℤ) : Prop :=
  ∃ p, ((W.on q t).ok i z ∧ (q.matA Z t ps).ok z p) ∧ (q.matB Z t ps).ok p x ∧ w = (q.matA Z t ps).val z p + (q.matB Z t ps).val p x

theorem way_honest (hZ : Sorted Z) (hq : q.x₀ ≤ q.x₁) (hm : Marks q.x₀ q.x₁ 0 ((ps.size : ℤ) - 1) (mark ps)) (h1 : q.n0 ≤ i) (h2 : i ≤ q.n1) {w : ℤ}
    (h : Way q W t Z ps i z x w) : (t.shape (W.lo i)).Feas z x ∧ w ≤ q.H Z z x := by
  obtain ⟨p, ⟨a1, a2⟩, a3, rfl⟩ := h
  have a := (okA hm).1 a2
  have b := (okB hm).1 a3
  have c := hm.col p a.1.2.1 a.1.2.2
  exact ⟨(feas_term hq h1 h2).2 ⟨a1, (okS (Z := Z) hq).2 ⟨⟨a.1.1, b.1.2⟩, a.2.trans b.2⟩⟩, through_le hZ c.1 c.2 a.2 b.2⟩

theorem way_of_attains (hq : q.x₀ ≤ q.x₁) (hm : Marks q.x₀ q.x₁ 0 ((ps.size : ℤ) - 1) (mark ps)) (h1 : q.n0 ≤ i) (h2 : i ≤ q.n1)
    (f : (t.shape (W.lo i)).Feas z x) (h : Attains Z q.x₀ q.x₁ ps.toList z x) : Way q W t Z ps i z x (q.H Z z x) := by
  obtain ⟨a, hp, b, c, e⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  have hk' : k < ps.size := by simpa using hk
  have m : mark ps (k : ℤ) = ps.toList[k] := by simp [mark, Array.getD, hk']
  obtain ⟨f1, f2⟩ := (feas_term (Z := Z) hq h1 h2).1 f
  have f3 := (okS hq).1 f2
  exact ⟨k, ⟨f1, (okA hm).2 ⟨⟨f3.1.1, by omega, by omega⟩, by rw [m]; exact b⟩⟩, (okB hm).2 ⟨⟨⟨by omega, by omega⟩, f3.1.2⟩, by rw [m]; exact c⟩,
    by rw [← m] at e; exact e.symm⟩

/-- What layer number `k` offers. -/
def Bids (q : Spot) (W : Inputs) (t : Term) (Ls : Array (Option LayerSt)) (Z : List Point) (i : ℤ) (k : ℕ) (z x w : ℤ) : Prop :=
  ∃ L, Ls.getD k none = some L ∧ Way q W t Z L.ps i z x w

variable {Ls : Array (Option LayerSt)} {Ms : List (List Point)}

/-- The layers are given, with their marks. -/
def Laid (q : Spot) (Ls : Array (Option LayerSt)) (Ms : List (List Point)) : Prop := Ls.size = Ms.length ∧ ∀ k, match Ls.getD k none with
  | none => Ms.getD k [] = []
  | some L => L.ps.toList = Ms.getD k [] ∧ Marks q.x₀ q.x₁ 0 ((L.ps.size : ℤ) - 1) (mark L.ps)

theorem Laid.marks (h : Laid q Ls Ms) {k : ℕ} {L : LayerSt} (e : Ls.getD k none = some L) :
    L.ps.toList = Ms.getD k [] ∧ Marks q.x₀ q.x₁ 0 ((L.ps.size : ℤ) - 1) (mark L.ps) := by
  have := h.2 k; rw [e] at this; exact this

theorem honest (hl : Laid q Ls Ms) (hZ : Sorted Z) (hq : q.x₀ ≤ q.x₁) (h1 : q.n0 ≤ i) (h2 : i ≤ q.n1) :
    Honest (t.shape (W.lo i)) (q.H Z) fun (k : Fin Ls.size) => Bids q W t Ls Z i k := by
  rintro k z x w ⟨L, e, h⟩
  exact way_honest hZ hq (hl.marks e).2 h1 h2 h

/-- The number of members with a property, as a list and as a set of places. -/
theorem card_places {α : Type} (P : α → Prop) [DecidablePred P] : ∀ l : List α, (l.filter fun x => decide (P x)).length = (Finset.univ.filter fun k : Fin l.length => P l[k]).card
  | [] => rfl
  | a :: l => by
    have e := Fin.card_filter_univ_succ fun k : Fin (l.length + 1) => P (a :: l)[k]
    have ih := card_places P l
    rw [List.filter_cons]
    refine Eq.trans ?_ e.symm
    change _ = if P a then (Finset.univ.filter fun k : Fin l.length => P l[k]).card + 1 else (Finset.univ.filter fun k : Fin l.length => P l[k]).card
    rw [← ih]
    by_cases h : P a <;> simp [h]

/-- **The certificate of the term, for one name.** -/
theorem sure (hl : Laid q Ls Ms) (hq : q.x₀ ≤ q.x₁) (h1 : q.n0 ≤ i) (h2 : i ≤ q.n1) (hc : Cert Z q.x₀ q.x₁ t Ms) :
    Sure (t.shape (W.lo i)) (q.H Z) fun (k : Fin Ls.size) => Bids q W t Ls Z i k := by
  classical
  intro z x f
  have f' := (okS hq).1 ((feas_term (Z := Z) hq h1 h2).1 f).2
  have h := hc z x ⟨f'.1.1.1, f'.1.1.2, f'.1.2.1, f'.1.2.2, f'.2⟩
  rw [card_places (fun M => Attains Z q.x₀ q.x₁ M z x) Ms] at h
  rw [Fintype.card_fin]
  refine lt_of_eq_of_lt (congrArg (3 * ·) hl.1) (h.trans_le (Nat.mul_le_mul_left 4 ?_))
  have inj : Function.Injective fun k : Fin Ms.length => (⟨k.1, by have := k.2; have := hl.1; omega⟩ : Fin Ls.size) := fun a b e => Fin.ext (Fin.mk.inj_iff.1 e)
  refine (Finset.card_map ⟨_, inj⟩).symm.trans_le (Finset.card_le_card ?_)
  intro k hk
  obtain ⟨k, hm, rfl⟩ := Finset.mem_map.1 hk
  have hk := (Finset.mem_filter.1 hm).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  have g : Ms.getD k.1 [] = Ms[k] := by simp
  have hL := hl.2 k.1
  change Bids q W t Ls Z i k.1 z x (q.H Z z x)
  cases e : Ls.getD k.1 none with
  | none =>
    rw [e] at hL
    rw [g] at hL
    obtain ⟨p, hp, -⟩ := hk
    rw [hL] at hp; simp at hp
  | some L =>
    rw [e] at hL
    exact ⟨L, e, way_of_attains hq hL.2 h1 h2 f (by rw [hL.1, g]; exact hk)⟩

/-! ### The cells of a layer have the best offers -/

variable {G₀ : TermGeo σs σl} {Q k : ℕ} {L : LayerSt} {b U V : ℤ → ℤ} {C : Cell × Cell}

/-- The entries of both contexts. -/
def RowsAt (K : Inner σs σl) (q : Spot) (I : Ink) (t : Term) (G₀ : TermGeo σs σl) (k : ℕ) (L : LayerSt) (Z : List Point) : Prop :=
  Rows (ctxA K q I t G₀ k L) (q.matA Z t L.ps) (upOf L.ps) ∧ Rows (ctxB K q I t G₀ k L) (q.matB Z t L.ps) fun p => max t.v (mark L.ps p).2

/-- The terminals that the layer has for the name. -/
theorem layer_col (hr : RowsAt K q I t G₀ k L Z) (H : LayerAt K q I W t G₀ Q Z i b k L C U V) : C.2.x0 ≤ x ∧ x ≤ t.w ↔ ∃ z w, Way q W t Z L.ps i z x w := by
  have e : C.2.x0 ≤ x ∧ x ≤ t.w ↔ C.2.x0 ≤ x ∧ x ≤ (ctxB K q I t G₀ k L).B.x1 := Iff.rfl
  rw [e, ← H.2.col_iff, H.2.col hr.2]
  constructor
  · rintro ⟨p, ⟨z, h1, h2⟩, h3⟩; exact ⟨z, _, p, ⟨h1, h2⟩, h3, rfl⟩
  · rintro ⟨z, _, p, ⟨h1, h2⟩, h3, -⟩; exact ⟨p, ⟨z, h1, h2⟩, h3⟩

/-- **The value of the layer.** -/
theorem layer_value (hr : RowsAt K q I t G₀ k L Z) (H : LayerAt K q I W t G₀ Q Z i b k L C U V) (hx : C.2.x0 ≤ x ∧ x ≤ t.w) :
    IsGreatest {v | ∃ z w, Way q W t Z L.ps i z x w ∧ v = b z + w} (V x) := by
  have col := H.2.col_iff.2 hx
  have h := Meet.two_stage H.1.shape_good H.1.top H.2.top (fun p hp => (H.1.col hr.1).2 ((H.2.1 p).2 ⟨hp.1, Int.lt_add_one_iff.1 hp.2⟩).1) col
  constructor
  · obtain ⟨z, p, f, g, e⟩ := h.1
    exact ⟨z, _, ⟨p, (H.1.feas hr.1).1 f, ((H.2.feas hr.2).1 g).2, rfl⟩, by rw [e]; ring⟩
  · rintro _ ⟨z, _, ⟨p, f, g, rfl⟩, rfl⟩
    exact h.2 ⟨z, p, (H.1.feas hr.1).2 f, (H.2.feas hr.2).2 ⟨⟨z, f⟩, g⟩, by ring⟩

/-- **With the extreme sites**: `p`, `p'` the extreme best marks, `z` the first best site of `p`, `z'` the last one of `p'`. -/
theorem layer_ends (hr : RowsAt K q I t G₀ k L Z) (H : LayerAt K q I W t G₀ Q Z i b k L C U V) (hx : C.2.x0 ≤ x ∧ x ≤ t.w) {p p' z z' : ℤ}
    (hp : IsLeast {p | Wins (C.2.shape (ctxB K q I t G₀ k L) fun p => max t.v (mark L.ps p).2) U (q.matB Z t L.ps).val V p x} p)
    (hz : IsLeast {z | Wins (C.1.shape (ctxA K q I t G₀ k L) (upOf L.ps)) b (q.matA Z t L.ps).val U z p} z)
    (hp' : IsGreatest {p | Wins (C.2.shape (ctxB K q I t G₀ k L) fun p => max t.v (mark L.ps p).2) U (q.matB Z t L.ps).val V p x} p')
    (hz' : IsGreatest {z | Wins (C.1.shape (ctxA K q I t G₀ k L) (upOf L.ps)) b (q.matA Z t L.ps).val U z p'} z') :
    Sums (fun v z => ∃ w, Way q W t Z L.ps i z x w ∧ v = b z + w) (some (V x, z, z')) := by
  have h := Meet.layer_extremes H.1.shape_good H.1.rising H.1.top H.2.top hp hz hp' hz'
  have e : {z | ∃ p, Meet.Pair (C.1.shape (ctxA K q I t G₀ k L) (upOf L.ps)) b (q.matA Z t L.ps).val (C.2.shape (ctxB K q I t G₀ k L) fun p => max t.v (mark L.ps p).2)
      (q.matB Z t L.ps).val V z p x} = {z | ∃ w, Way q W t Z L.ps i z x w ∧ V x = b z + w} := by
    ext z
    constructor
    · rintro ⟨p, f, g, e⟩
      exact ⟨_, ⟨p, (H.1.feas hr.1).1 f, ((H.2.feas hr.2).1 g).2, rfl⟩, by linarith⟩
    · rintro ⟨_, ⟨p, f, g, rfl⟩, e⟩
      exact ⟨p, (H.1.feas hr.1).2 f, (H.2.feas hr.2).2 ⟨⟨z, f⟩, g⟩, by linarith⟩
  rw [e] at h
  exact ⟨fun v z ⟨w, h1, h2⟩ => (layer_value hr H hx).2 ⟨z, w, h1, h2⟩, h.1, h.2⟩

end RangeLIS.BelowHalf.Piece
