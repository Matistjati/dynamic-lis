module

public import RangeLIS.BelowHalf.PieceTermDefs

/-!
# Part 7: one cell of a term

`CellAt` (a cell with the rows and entries of a matrix) together with `CellGood`.

* `feas_cell`, `feas_term`: the entries of a cell, and of the term for one name, in terms of the matrices.
* `cellAt_make`, `cellAt_ask`, `cellAt_weight`, `cellAt_turn`: the four operations. `CellAt.rests`: a cell stays right if its entries do not change.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open Ord (PMat IsProd)
open Meet (Shape Mat Rising Wins Edit)
open DynLIS.CubeOuter (Price)

variable {X : Ctx} {n κ₀ κ : ℕ} {F M M' : PMat} {lo ad : ℤ → ℤ} {R : ℤ → Prop} {b b' G G' : ℤ → ℤ} {C : Cell} {Q : ℕ}

/-- The entries of the matrix, as the family of a context has them. -/
def Rows (X : Ctx) (M : PMat) (ad : ℤ → ℤ) : Prop := ∀ z x, M.ok z x ↔ (X.B.s0 ≤ z ∧ z ≤ X.B.s1) ∧ ad z ≤ x ∧ x ≤ X.B.x1

theorem feas_cell (hM : Rows X M ad) (h : ∀ z, R z ∧ (∃ x, M.ok z x) ↔ C.s.lo ≤ z ∧ z ≤ C.s.hi) {z x : ℤ} : (C.shape X ad).Feas z x ↔ R z ∧ M.ok z x := by
  have e : (C.shape X ad).Feas z x ↔ (C.s.lo ≤ z ∧ z < C.s.hi + 1) ∧ ad z ≤ x ∧ x < X.B.x1 + 1 := Iff.rfl
  rw [e, Int.lt_add_one_iff, Int.lt_add_one_iff, ← h z, hM]
  constructor
  · rintro ⟨⟨h1, y, h2⟩, h3⟩
    exact ⟨h1, ((hM z y).1 h2).1, h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, x, (hM z x).2 h2⟩, h2.2⟩

theorem CellAt.feas (H : CellAt X n Q ad R M b G C) (hM : Rows X M ad) {z x : ℤ} : (C.shape X ad).Feas z x ↔ R z ∧ M.ok z x := feas_cell hM H.1

theorem CellAt.top (H : CellAt X n Q ad R M b G C) : Meet.Top (C.shape X ad) b M.val G := H.2.good.2.2.2.2
theorem CellAt.shape_good (H : CellAt X n Q ad R M b G C) : (C.shape X ad).Good := H.2.good.1
theorem CellAt.rising (H : CellAt X n Q ad R M b G C) : Rising (C.shape X ad) M.val := H.2.good.2.2.2.1

/-- A column of the cell is an argument that some row has. -/
theorem CellAt.col (H : CellAt X n Q ad R M b G C) (hM : Rows X M ad) {x : ℤ} : (C.shape X ad).Col x ↔ ∃ z, R z ∧ M.ok z x := by
  constructor
  · intro hx
    obtain ⟨z, f, -⟩ := H.top.hit x hx
    exact ⟨z, (H.feas hM).1 f⟩
  · rintro ⟨z, h⟩; exact H.shape_good.first ((H.feas hM).2 h)

/-- A column of the cell in numbers. -/
theorem CellAt.col_iff (H : CellAt X n Q ad R M b G C) {x : ℤ} : (C.shape X ad).Col x ↔ C.x0 ≤ x ∧ x ≤ X.B.x1 := by
  rw [H.2.good.2.2.1]
  exact and_congr Iff.rfl Int.lt_add_one_iff

/-- The maxima that a cell has are determined. -/
theorem CellAt.unique (H : CellAt X n Q ad R M b G C) (hM : Rows X M ad) {x v : ℤ} (hx : (C.shape X ad).Col x) (h : IsGreatest {v | ∃ z, (R z ∧ M.ok z x) ∧ v = b z + M.val z x} v) :
    v = G x := by
  refine h.unique ⟨?_, ?_⟩
  · obtain ⟨z, f, e⟩ := H.top.hit x hx
    exact ⟨z, (H.feas hM).1 f, e.symm⟩
  · rintro _ ⟨z, f, rfl⟩
    exact H.top.le z x ((H.feas hM).2 f)

theorem CellAt.congr (H : CellAt X n Q ad R M b G C) (hM : Rows X M ad) (hb : ∀ z, R z → (∃ x, M.ok z x) → b' z = b z)
    (hG : ∀ x, (∃ z, R z ∧ M.ok z x) → G' x = G x) : CellAt X n Q ad R M b' G' C :=
  ⟨H.1, H.2.congr (fun _ _ _ => rfl) (fun z hz => by
    have := (H.1 z).2 ⟨hz.1, Int.lt_add_one_iff.1 hz.2⟩; exact hb z this.1 this.2) fun x hx => hG x ((H.col hM).1 hx)⟩

/-- **The entries do not change.** -/
theorem CellAt.rests (H : CellAt X n Q ad R M b G C) (hM : Rows X M ad) (ok : M'.ok = M.ok) (h : Rests M M') : CellAt X n Q ad R M' b G C :=
  ⟨by rw [ok]; exact H.1, H.2.congr (fun z x f => h z x ((H.feas hM).1 f).2) (fun _ _ => rfl) fun _ _ => rfl⟩

/-! ### Increasing differences and masks -/

theorem rising_of_inc {S : Shape} {N : Mat} (hM : M.Inc) (hS : S.Good) (h : ∀ z x, S.Feas z x → M.ok z x) (e : N = M.val) : Rising S N := by
  subst e
  intro s t j k hs h1 f h2 hk
  exact (hM h1 h2 (h _ _ ((hS.up f hs h1).right h2 hk)) (h _ _ f)).2

theorem edit_of_ups {A : ℤ → ℤ → Prop} (H : Ups M M' A) (hc : ∀ z x, (C.shape X ad).Feas z x ↔ R z ∧ M.ok z x) (h0 : C.x0 = ad C.s.lo) (hg : (C.shape X ad).Good)
    (hR : ∀ z, C.s.lo ≤ z → z ≤ C.s.hi → R z) : Edit (C.shape X ad) M.val M'.val (C.cut X A) where
  sub z x h := (hc z x).2 ⟨hR z h.2.1.1 h.2.1.2, H.ok z x h.1⟩
  box := fun z w x y z' x' h1 h2 a1 a2 a3 a4 => ⟨H.box h1.1 h2.1 a1 a2 a3 a4, ⟨h1.2.1.1.trans a1, a2.trans h2.2.1.2⟩, h1.2.2.1.trans a3, a4.trans h2.2.2.2⟩
  gain z x h := H.gain z x h.1
  same z x f h := H.same z x ((hc z x).1 f).2 fun a => h ⟨a, ⟨f.1.1, Int.lt_add_one_iff.1 f.1.2⟩, by
    rw [h0]; exact ⟨(hg.first f).1, Int.lt_add_one_iff.1 f.2.2⟩⟩

/-! ### The operations -/

variable {Q P : Price}

/-- The numbers of a context. -/
def Ctx.In (X : Ctx) (n : ℕ) (ad : ℤ → ℤ) : Prop := (-n ≤ X.B.s0 ∧ X.B.s1 ≤ n) ∧ -n ≤ ad X.B.s0 ∧ X.B.x1 ≤ n

section Ops

variable (hP : CellGood Q P) (H : X.Good n κ₀ κ F M lo ad) (hn : X.In n ad)
include hP H hn

theorem cellAt_make {i : ℤ} (h1 : X.B.n0 ≤ i) (h2 : i ≤ X.B.n1) (c : ℤ) : (Cell.make X i c).cost ≤ P.unit n κ ∧ match (Cell.make X i c).val with
    | none => ∀ z x, ¬ (F.ok i z ∧ M.ok z x)
    | some C => ∃ G, CellAt X n (Q.unit n κ) ad (F.ok i) M (fun z => F.val i z - c) G C := by
  obtain ⟨a1, a2⟩ := (hP n κ₀ κ X F M lo ad H hn.1 hn.2).1 i c h1 h2
  refine ⟨a1, ?_⟩
  generalize (Cell.make X i c).val = o at a2
  cases o with
  | none => exact a2
  | some C => exact ⟨a2.2.choose, a2.1, a2.2.choose_spec⟩

omit hP hn in
/-- The rows of a cell are sites of the context. -/
theorem CellAt.sites {M' : PMat} (ok : M'.ok = M.ok) (A : CellAt X n (Q.unit n κ) ad R M' b G C) : X.B.s0 ≤ C.s.lo ∧ C.s.hi ≤ X.B.s1 := by
  have h := A.2.good.2.1
  obtain ⟨-, x, h1⟩ := (A.1 C.s.lo).2 ⟨le_rfl, h⟩
  obtain ⟨-, y, h2⟩ := (A.1 C.s.hi).2 ⟨h, le_rfl⟩
  rw [ok] at h1 h2
  exact ⟨((H.fam.okM _ _).1 h1).1.1, ((H.fam.okM _ _).1 h2).1.2⟩

omit hn hP in
theorem readsMat {m : ℤ → ℤ → Steps ℤ} {N : PMat} (ok : N.ok = M.ok) (A : CellAt X n (Q.unit n κ) ad R N b G C) (hm : MatReads m κ N) : Dual.ReadsMat m κ (C.shape X ad) N.val :=
  fun z x f => hm z x ((A.feas (by rw [Rows, ok]; exact H.fam.okM)).1 f).2

variable {N : PMat} {m : ℤ → ℤ → Steps ℤ} (ok : N.ok = M.ok) (A : CellAt X n (Q.unit n κ) ad R N b G C) (hm : MatReads m κ N)
include ok A hm

theorem cellAt_ask {x : ℤ} (hx : (C.shape X ad).Col x) : (C.ask X m x).cost ≤ P.unit n κ ∧ (C.ask X m x).val.1 = G x ∧
    IsLeast {z | Wins (C.shape X ad) b N.val G z x} (C.ask X m x).val.2.1 ∧ IsGreatest {z | Wins (C.shape X ad) b N.val G z x} (C.ask X m x).val.2.2 := by
  obtain ⟨a1, a2⟩ := ((hP n κ₀ κ X F M lo ad H hn.1 hn.2).2 C m N.val b G A.2 (A.sites H ok) (readsMat H ok A hm)).1 x hx
  exact ⟨a2, a1⟩

theorem cellAt_weight (up : Bool) (v w : ℤ) : let r := C.weight X m up v w
    r.cost ≤ P.unit n κ ∧ CellAt X n (Q.unit n κ) ad R N (shifted up v w b) (bent up r.val.2 G) r.val.1 ∧
      (r.val.2.1 ≤ r.val.2.2 → C.x0 ≤ r.val.2.1 ∧ r.val.2.2 ≤ X.B.x1) := by
  obtain ⟨a1, a2, a3, a4⟩ := ((hP n κ₀ κ X F M lo ad H hn.1 hn.2).2 C m N.val b G A.2 (A.sites H ok) (readsMat H ok A hm)).2.1 up v w
  exact ⟨a4, ⟨by rw [a1.1]; exact A.1, a2⟩, a3⟩

theorem cellAt_turn (up : Bool) {D : Mask} {N' : PMat} {m' : ℤ → ℤ → Steps ℤ} (ok' : N'.ok = M.ok) (inc : N'.Inc) (hm' : MatReads m' κ N') {D' : ℤ → ℤ → Prop}
    (hD : MaskReads n κ D D') (hE : if up then Ups N N' D' else Ups N' N D') : let r := C.matrix X m m' up D
    r.cost ≤ P.unit n κ ∧ CellAt X n (Q.unit n κ) ad R N' b (bent up r.val.2 G) r.val.1 ∧ (r.val.2.1 ≤ r.val.2.2 → C.x0 ≤ r.val.2.1 ∧ r.val.2.2 ≤ X.B.x1) := by
  have hr : Rows X N ad := by rw [Rows, ok]; exact H.fam.okM
  have hr' : Rows X N' ad := by rw [Rows, ok']; exact H.fam.okM
  have fe : ∀ z x, (C.shape X ad).Feas z x ↔ R z ∧ N.ok z x := fun z x => A.feas hr
  have fe' : ∀ z x, (C.shape X ad).Feas z x ↔ R z ∧ N'.ok z x := fun z x => by rw [fe, ok, ok']
  have rows : ∀ z, C.s.lo ≤ z → z ≤ C.s.hi → R z := fun z h1 h2 => ((A.1 z).2 ⟨h1, h2⟩).1
  obtain ⟨a1, a2, a3, a4⟩ := ((hP n κ₀ κ X F M lo ad H hn.1 hn.2).2 C m N.val b G A.2 (A.sites H ok) (readsMat H ok A hm)).2.2 up D N'.val m' D'
    (fun z x f => hm' z x ((fe' z x).1 f).2) (rising_of_inc inc A.shape_good (fun z x f => ((fe' z x).1 f).2) rfl) hD (by
      cases up with
      | true => exact edit_of_ups hE fe A.2.good.2.2.1 A.shape_good rows
      | false => exact edit_of_ups hE fe' A.2.good.2.2.1 A.shape_good rows)
  exact ⟨a4, ⟨by rw [a1.1, ok', ← ok]; exact A.1, a2⟩, a3⟩

end Ops

end RangeLIS.BelowHalf.Piece
