module

public import RangeLIS.BelowHalf.PieceASeat
public import RangeLIS.BelowHalf.SelGrid

/-!
# Part 7, the geometry of a small piece: the states of the imported indices

* `Same`: two matrices with the same entries. All that the selectors promise passes over (`right_same`, `prod_same`). It is used between the grid and the points of one span.
* `Imported`: the contracts of the indices (`ShortGoodS`, `LegsGoodS`), for the piece `q`.
* **`Own`**: the states in a version belong to the points of the span. The points are `band Z l w`, so an edit elsewhere leaves `Own` as it is. Each index has its own age.
* **`own_eyes`**: then all readers are right (`Eyes`).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open Ord (PMat IsProd Win Best Least Greatest offer gridMat)
open DynLIS.CubeOuter (lg Price ShortOps LegOps)
open DynLIS.CubeBlock (LegsGoodS ShortGoodS)

variable {σs σl : Type} {q : Spot} {Z Z₀ : List Point} {l w : ℤ}

/-! ### Equal matrices -/

structure Same (M M' : PMat) : Prop where
  ok : ∀ z x, M.ok z x ↔ M'.ok z x
  val : ∀ z x, M.ok z x → M.val z x = M'.val z x

variable {M M' A B C F : PMat} {x : ℤ}

theorem Same.symm (h : Same M M') : Same M' M := ⟨fun z x => (h.ok z x).symm, fun z x hz => (h.val z x ((h.ok z x).2 hz)).symm⟩

theorem Same.win (h : Same A B) {z : ℤ} (hz : Win A x z) : Win B x z :=
  ⟨(h.ok x z).1 hz.1, fun y hy => by have hy' := (h.ok x y).2 hy; rw [← h.val x y hy', ← h.val x z hz.1]; exact hz.2 y hy'⟩

theorem Same.best (h : Same A B) {v : ℤ} (hv : Best A x v) : Best B x v := by
  obtain ⟨z, hz, e⟩ := hv; exact ⟨z, h.win hz, by rw [← h.val x z hz.1]; exact e⟩

theorem Same.answer (h : Same A B) {o : Option (ℤ × ℤ × ℤ)} (ho : IsAnswer A x o) : IsAnswer B x o := by
  match o with
  | none => exact fun z hz => ho z ((h.ok x z).2 hz)
  | some (v, l, g) => exact ⟨h.best ho.1, ⟨h.win ho.2.1.1, fun y hy => ho.2.1.2 y (h.symm.win hy)⟩, h.win ho.2.2.1, fun y hy => ho.2.2.2 y (h.symm.win hy)⟩

theorem Same.isBest (h : Same A B) {o : Option ℤ} (ho : IsBest A x o) : IsBest B x o := by
  match o with
  | none => exact fun z hz => ho z ((h.ok x z).2 hz)
  | some v => exact h.best ho

theorem Same.offer (h : Same M M') (F : PMat) (i : ℤ) : Same (offer F M i) (offer F M' i) :=
  ⟨fun j z => and_congr_right fun _ => h.ok z j, fun j z hz => by simp only [Ord.offer, h.val z j hz.2]⟩

theorem Same.within (h : Same A B) (a b : ℤ) : Same (within A a b) (within B a b) :=
  ⟨fun j z => and_congr_right fun _ => h.ok j z, fun j z hz => h.val j z hz.2⟩

theorem right_same (h : Same M M') {S : Src} {Fr : Frame} {T : Tree} {κ κ' : ℕ} (hκ : κ ≤ κ') (hr : Right S Fr T F M κ) : Right S Fr T F M' κ' := fun i x a b i1 i2 hx =>
  have ⟨⟨a1, a2⟩, a3, a4⟩ := hr i x a b i1 i2 hx
  have s := (h.offer F i).within a b
  ⟨⟨s.answer a1, a2.trans hκ⟩, s.isBest a3, a4.trans hκ⟩

theorem prod_same (h : Same M M') (hC : IsProd F M C) : IsProd F M' C := fun i j =>
  ⟨(hC i j).1.trans (exists_congr fun z => and_congr_right fun _ => h.ok z j), fun hc => (h.offer F i).best ((hC i j).2 hc)⟩

theorem reads_same (h : Same M M') {R : ℤ → ℤ → Steps ℤ} {κ κ' : ℕ} (hκ : κ ≤ κ') (hR : MatReads R κ M) : MatReads R κ' M' := fun z x hz =>
  have hz' := (h.ok z x).2 hz
  ⟨(hR z x hz').1.trans (h.val z x hz'), (hR z x hz').2.trans hκ⟩

/-- The points of the span are enough. -/
theorem band_same {I J : ℤ → Prop} {s t : ℤ → Point} (hs : ∀ i, I i → l ≤ (s i).2) (ht : ∀ j, J j → (t j).2 ≤ w) :
    Same (gridMat (band Z l w) I J s t) (gridMat Z I J s t) :=
  ⟨fun _ _ => Iff.rfl, fun i j h => score_band (hs i h.1.1) (ht j h.1.2)⟩

theorem matS_same {t : Term} (_h : q.Takes t) : Same (q.matS (band Z t.l t.w) t) (q.matS Z t) := band_same (fun _ h => h.1) fun _ h => h.2

theorem matA_same {t : Term} {ps : Array Point} (h : Rim q t ps) : Same (q.matA (band Z t.l t.w) t ps) (q.matA Z t ps) :=
  band_same (fun _ h => h.1) fun p hp => (h.inside p hp.1 hp.2).2.2

theorem matB_same {t : Term} {ps : Array Point} (h : Rim q t ps) : Same (q.matB (band Z t.l t.w) t ps) (q.matB Z t ps) :=
  band_same (fun p hp => (h.inside p hp.1 hp.2).2.1.le) fun _ h => h.2

/-! ### The imported indices -/

/-- The invariants of the imported indices, for each piece. -/
structure Keep (σs σl : Type) where
  legs : Spot → σl → DynLIS.CubeOuter.Win → List Point → List Point → ℕ → Prop
  shorts : Spot → σs → DynLIS.CubeOuter.Win → List Point → ℕ → Prop

structure Imported (K : Inner σs σl) (V : Keep σs σl) (PL PS : Price) : Prop where
  legs : ∀ q, LegsGoodS (K.legs q) (V.legs q) PL q.T q.n q.x₀ q.x₁
  shorts : ∀ q, ShortGoodS (K.shorts q) (V.shorts q) PS q.T q.n q.x₀ q.x₁

/-- **The indices of the term belong to the points `Y` of its span.** `m`: how many it had at the installation, for the price of the legs. -/
def Own (V : Keep σs σl) (q : Spot) (t : Term) (m : ℕ) (Y : List Point) (age : ℕ) (B : TermSt) (G : TermGeo σs σl) : Prop :=
  match B, G with
  | .short _, .short s => ∃ a ≤ age, V.shorts q s (winOf t 0) Y a
  | .high Ls, .high Gs => Gs.size = Ls.size ∧ ∃ k, ∀ j L, Ls.getD j none = some L → (L.ps.size + 1) * (1 + 2 ^ k) * q.T ≤ 4 * m ∧
      ∃ s, Gs.getD j none = some s ∧ ∃ a ≤ age, V.legs q s (winOf t k) Y L.ps.toList a
  | _, _ => False

/-- The marks of all layers. -/
def Rims (q : Spot) (t : Term) (B : TermSt) : Prop := ∀ Ls, B = .high Ls → ∀ j L, Ls.getD j none = some L → Rim q t L.ps

theorem getD_some {α : Type} {a : Array (Option α)} {j : ℕ} {x : α} (h : a.getD j none = some x) : a[j]? = some (some x) := by
  by_cases hj : j < a.size
  · simpa [Array.getD, hj] using h
  · simp [Array.getD, hj] at h

variable {K : Inner σs σl} {V : Keep σs σl} {PL PS : Price}

/-- **The readers are right**, for the points of the span. -/
theorem own_reads (I : Imported K V PL PS) (hT : 1 ≤ q.T) {t : Term} (_ht : q.Takes t) {m age : ℕ} {Y : List Point} {B : TermSt} {G : TermGeo σs σl} (hr : Rims q t B)
    (h : Own V q t m Y age B G) : Eyes K q t (PL.unit q.n 0 + PS.unit q.n 0) Y B G := by
  match B, G with
  | .short T, .short s =>
    obtain ⟨a, -, hs⟩ := h
    intro i j hij
    have le : i ≤ j := hij.2.2
    obtain ⟨c1, c2⟩ := (I.shorts q hT).1 s _ Y a hs i j le ((winOf_covers t 0 i j).2 ⟨hij.1.1.1, hij.1.2.2⟩)
    exact ⟨c1, c2.trans (Nat.le_add_left _ _)⟩
  | .high Ls, .high Gs =>
    obtain ⟨-, k, H⟩ := h
    intro j L hL
    obtain ⟨-, s, e, a, -, hs⟩ := H j L hL
    have e := getD_some e
    have r := hr Ls rfl j L hL
    have rd := (I.legs q hT).1 s _ Y _ a hs
    constructor
    · intro i p hp
      have mk := mark_mem hp.1.2.1 hp.1.2.2
      obtain ⟨c1, c2⟩ := (rd p.toNat _ mk.2).1 i hp.2.2 ((winOf_covers t k i _).2 ⟨hp.1.1.1, (r.inside p hp.1.2.1 hp.1.2.2).2.2⟩)
      simp only [TermGeo.eyeA, e]
      exact ⟨c1, c2.trans (Nat.le_add_right _ _)⟩
    · intro p j' hp
      have mk := mark_mem hp.1.1.1 hp.1.1.2
      obtain ⟨c1, c2⟩ := (rd p.toNat _ mk.2).2 j' hp.2.2 ((winOf_covers t k _ j').2 ⟨(r.inside p hp.1.1.1 hp.1.1.2).2.1.le, hp.1.2.2⟩)
      simp only [TermGeo.eyeB, e]
      exact ⟨c1, c2.trans (Nat.le_add_right _ _)⟩
  | .short _, .high _ => exact h.elim
  | .high _, .short _ => exact h.elim

/-- From the points of the span to the grid. -/
theorem eyes_grid {t : Term} (ht : q.Takes t) {κ κ' : ℕ} (hκ : κ ≤ κ') {B : TermSt} {G : TermGeo σs σl} (hr : Rims q t B) (h : Eyes K q t κ (band Z t.l t.w) B G) :
    Eyes K q t κ' Z B G := by
  match B with
  | .short T => exact reads_same (matS_same ht) hκ h
  | .high Ls => exact fun j L hL => ⟨reads_same (matA_same (hr Ls rfl j L hL)) hκ (h j L hL).1, reads_same (matB_same (hr Ls rfl j L hL)) hκ (h j L hL).2⟩

theorem own_eyes (I : Imported K V PL PS) (hT : 1 ≤ q.T) {t : Term} (ht : q.Takes t) {m age κ : ℕ} (hκ : PL.unit q.n 0 + PS.unit q.n 0 ≤ κ) {B : TermSt} {G : TermGeo σs σl}
    (hr : Rims q t B) (h : Own V q t m (band Z t.l t.w) age B G) : Eyes K q t κ Z B G := eyes_grid ht hκ hr (own_reads I hT ht hr h)

theorem Own.older {t : Term} {m age age' : ℕ} (h' : age ≤ age') {Y : List Point} {B : TermSt} {G : TermGeo σs σl} (h : Own V q t m Y age B G) : Own V q t m Y age' B G := by
  match B, G with
  | .short _, .short _ => obtain ⟨a, h1, h2⟩ := h; exact ⟨a, h1.trans h', h2⟩
  | .high _, .high _ =>
    obtain ⟨h1, k, h2⟩ := h
    exact ⟨h1, k, fun j L hL => let ⟨c, s, e, a, h3, h4⟩ := h2 j L hL; ⟨c, s, e, a, h3.trans h', h4⟩⟩
  | .short _, .high _ => exact h.elim
  | .high _, .short _ => exact h.elim

/-- The marks of a term that the installation has laid out. -/
theorem rims_of (hh : q.Holds Z₀) {e : Entry} (hs : Seat q Z₀ e) {I : Ink} {W : Inputs} {κ₀ κ : ℕ} {B : TermSt × TermGeo σs σl}
    (hf : Fixed K q I W e.term κ₀ κ Z₀ (layersS q.B q.ws e.pts).val.2 B) : Rims q e.term B.1 := by
  obtain ⟨B, G⟩ := B
  intro Ls hB j L hL
  change B = _ at hB
  subst hB
  have := hf.2 j
  simp only [hL] at this
  have ne : (layersS q.B q.ws e.pts).val.2.getD j [] ≠ [] := by
    rw [← this.1]; intro h
    have := this.2.size.1
    have := congrArg List.length h
    simp only [Array.length_toList, List.length_nil] at this; omega
  refine rim_of hh hs ?_
  rw [this.1]
  have hj : j < (layersS q.B q.ws e.pts).val.2.length := by
    by_contra h
    exact ne (List.getD_eq_default _ _ (not_lt.1 h))
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

end RangeLIS.BelowHalf.Piece
