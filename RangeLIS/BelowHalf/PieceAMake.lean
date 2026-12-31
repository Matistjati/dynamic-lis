module

public import RangeLIS.BelowHalf.PieceAOwn

/-!
# Part 7, the geometry of a small piece: the installation of one term with a short index, and of one layer

* `names_of`, `names_read`: the inputs of the piece, for the sites of a term.
* **`make_short`**: leaves and low rectangles: index and selector are right, for `m + T` units.
* **`layer_fixed`**: the selectors of one layer are right, for `m + r` units, if its leg index is.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open Ord (PMat IsProd exists_prod)
open DynLIS.CubeOuter (lg Price)
open DynLIS.CubeBlock (Fit)

variable {σs σl : Type} {A : Setup} {K : Inner σs σl} {V : Keep σs σl} {PL PS P₁ P₂ : Price} {e : Entry} {κ κ₁ : ℕ}

/-! ### The names of a term -/

theorem names_of (hA : A.Good) {t : Term} (ht : A.q.Takes t) (hi : A.q.a ≤ t.l ∧ t.w ≤ A.q.b) : Names A.q.n0 A.q.n1 t.l t.h (A.W.on A.q t) A.W.lo where
  ok _ _ := Iff.rfl
  mono i k h1 h2 h3 := hA.inputs.later i k h1 h2 h3
  inc := by
    rintro i t' j k h1 h2 ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5⟩
    have lo := hA.inputs.later i t' a1 h1 b2
    have := ht.right
    refine ⟨⟨⟨⟨a1, a2⟩, ⟨b3, b4⟩, ?_⟩, ⟨b1, b2⟩, ⟨a3, a4⟩, ?_⟩, hA.inputs.inc i t' j k a1 h1 b2 b5 h2 (by omega)⟩
    · change A.W.lo i ≤ j; omega
    · change A.W.lo t' ≤ k; omega
  rise := by
    rintro i z ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ ⟨-, ⟨b3, b4⟩, -⟩
    have := ht.right
    exact hA.inputs.rise i z a1 a2 a5 (by omega)

theorem names_read (hA : A.Good) {t : Term} (ht : A.q.Takes t) (hi : A.q.a ≤ t.l ∧ t.w ≤ A.q.b) : NameReads A.I.wt A.I.low A.κ A.q.n0 A.q.n1 (A.W.on A.q t) A.W.lo :=
  ⟨fun i z ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ => hA.reads.wt i z a1 a2 a5 (by have := ht.right; omega), fun i h1 h2 => hA.reads.low i h1 h2⟩

theorem names_within (q : Spot) (W : Inputs) (t : Term) : (W.on q t).Within t.l t.h := fun _ _ h => h.2.1

theorem reads_more {R : ℤ → ℤ → Steps ℤ} {M : PMat} (h : κ₁ ≤ κ) (H : MatReads R κ₁ M) : MatReads R κ M := fun z x hz => (H z x hz).imp id h.trans'

theorem names_more {b : ℤ → ℤ → Steps ℤ} {low : ℤ → Steps ℤ} {n0 n1 : ℤ} {F : PMat} {lo : ℤ → ℤ} (h : κ₁ ≤ κ) (H : NameReads b low κ₁ n0 n1 F lo) :
    NameReads b low κ n0 n1 F lo := ⟨fun i z hz => (H.1 i z hz).imp id h.trans', fun i h1 h2 => (H.2 i h1 h2).imp id h.trans'⟩

theorem src_more {S : Src} {B : Frame} {F M : PMat} {lo ad : ℤ → ℤ} (h : κ₁ ≤ κ) (H : S.Reads κ₁ B F M lo ad) : S.Reads κ B F M lo ad :=
  ⟨fun i z hz => (H.F i z hz).imp id h.trans', fun i z hz => (H.M i z hz).imp id h.trans', fun i h1 h2 => (H.low i h1 h2).imp id h.trans',
    fun i h1 h2 => (H.adm i h1 h2).imp id h.trans'⟩

/-! ### The points of a term -/

/-- What the points of the span satisfy; `Y` is `band Z₀ l w`. -/
structure Lot (q : Spot) (Y : List Point) : Prop where
  sorted : Sorted Y
  heights : (Y.map Prod.snd).Nodup
  size : Y.length ≤ q.n
  small : DynLIS.CubeBlock.Small q.n q.x₀ q.x₁ Y

theorem lot_of (hq : A.q.Good) {Z : List Point} (h : A.q.Holds Z) (l w : ℤ) : Lot A.q (band Z l w) where
  sorted := sorted_band h.sorted l w
  heights := h.heights.sublist (List.filter_sublist.map _)
  size := (List.length_filter_le _ _).trans h.size
  small := ⟨hq.cols.1, hq.cols.2, fun z hz _ _ => by
    have := (h.inside z (mem_band.1 hz).1).2
    have := hq.heights
    exact ⟨by omega, by omega⟩⟩

/-! ### Short indices -/

/-- **A leaf or a low rectangle.** -/
theorem make_short (H : Imported K V PL PS) (h₁ : ShortSel P₁) (hA : A.Good) (hs : Seat A.q A.Z₀ e) (hk : e.term.kind ≠ .high) (hκ₁ : A.κ + (PL.unit A.q.n 0 + PS.unit A.q.n 0) ≤ κ₁)
    (hκ : κ₁ + P₁.unit A.q.n κ₁ ≤ κ) (d : ℕ) (Ms : List (List Point)) : let r := make K A.q A.I d e
    ((e.term.kind = .high ↔ ∃ Ls, r.val.1 = .high Ls) ∧ Fixed K A.q A.I A.W e.term κ κ A.Z₀ Ms r.val) ∧ Own V A.q e.term e.pts.length e.pts 0 r.val.1 r.val.2 ∧
      r.cost ≤ (PS.unit A.q.n 0 + P₁.unit A.q.n κ₁) * (e.pts.length + A.q.T) := by
  have hq := hA.spot
  have hT := hq.scale.1
  have ht := hs.takes
  have L := lot_of hq hA.holds e.term.l e.term.w
  have wp := winOf_pts hA.holds e.term 0
  rw [← hs.pts] at L wp
  have low : DynLIS.CubeBlock.Low A.q.T (winOf e.term 0) e.pts A.q.x₀ A.q.x₁ := by
    unfold DynLIS.CubeBlock.Low; rw [wp]; have := hs.short hk; simpa [winOf] using this
  obtain ⟨b1, b2⟩ := (H.shorts A.q hT).2.1 (winOf e.term 0) e.pts L.sorted L.small rfl (by rw [wp]; exact L.size) low
  rw [wp] at b1 b2
  simp only [make, if_neg (mt Kind.isHigh_iff.1 hk), val_bind, val_pure, cost_bind, cost_pure]
  generalize hS : (A.q |> K.shorts).build (winOf e.term 0) e.pts = S at *
  have own : ∀ T, Own V A.q e.term e.pts.length e.pts 0 (.short T) (.short S.val) := fun T => ⟨0, le_rfl, b1⟩
  have rd : MatReads ((TermGeo.short S.val : TermGeo σs σl).eyeS K A.q) (PL.unit A.q.n 0 + PS.unit A.q.n 0) (A.q.matS e.pts e.term) :=
    own_reads H hT ht (B := .short (.one 0 0)) (fun Ls h => by cases h) (own _)
  have same := matS_same (Z := A.Z₀) ht
  rw [← hs.pts] at same
  have nm := names_of hA ht hs.inside
  have nr := names_read hA ht hs.inside
  have fits : Fits (A.q.frame e.term) (max e.term.v) A.q.n := by
    have := ht.low; have := ht.top; have := ht.right; have := ht.left; have := ht.mark
    refine ⟨hq.names, ht.site, ?_, ?_⟩ <;> simp only [Spot.frame] <;> omega
  obtain ⟨c1, c2⟩ := h₁ A.q.n κ₁ e.pts A.q.x₀ A.q.x₁ e.term.v (A.q.frame e.term) (A.W.on A.q e.term) A.W.lo A.I.wt A.I.low _ L.sorted L.heights hq.cols.1 L.size fits nm
    (names_more (by omega) nr) (reads_more (by omega) rd)
  refine ⟨⟨⟨fun h => absurd h hk, fun ⟨Ls, h⟩ => by cases h⟩, hk, ?_⟩, own _, ?_⟩
  · exact {
      fam := short_family hA.holds.sorted hq.cols.1 nm
      fits := fits
      reads := ⟨(names_more (by omega) nr).1, reads_same same (by omega) rd, (names_more (by omega) nr).2, fun z _ _ => ⟨rfl, Nat.zero_le _⟩⟩
      le := le_rfl
      right := right_same same (by omega) c2 }
  · have : P₁.unit A.q.n κ₁ * (e.pts.length + 1) ≤ P₁.unit A.q.n κ₁ * (e.pts.length + A.q.T) := Nat.mul_le_mul_left _ (by omega)
    have c1' : (buildShort (srcS K A.q A.I e.term (.short S.val)) (A.q.frame e.term) e.pts).cost ≤ P₁.unit A.q.n κ₁ * (e.pts.length + 1) := c1
    rw [Nat.add_mul]; omega

/-! ### One layer -/

/-- The heights of the marks as `legSrc` reads them. -/
theorem heights_read {q : Spot} {t : Term} (ps : Array Point) (κ : ℕ) :
    HighReads (q.frame2 t ps.size) (mark ps) (fun p => return (ps.getD p.toNat (0, 0)).2) κ := fun _ _ _ => ⟨rfl, Nat.zero_le _⟩

/-- **The selectors of one layer.** -/
theorem layer_fixed (h₂ : LegSel P₂) (hA : A.Good) (hs : Seat A.q A.Z₀ e) {ps : Array Point} (hr : Rim A.q e.term ps) (h0 : 0 < ps.size) (hn : ps.size ≤ A.q.n) {G : TermGeo σs σl} {k : ℕ}
    (ha : MatReads (G.eyeA K A.q k) κ₁ (A.q.matA e.pts e.term ps)) (hb : MatReads (G.eyeB K A.q k) κ₁ (A.q.matB e.pts e.term ps)) (hκ₁ : A.κ ≤ κ₁)
    (hκ : 3 * (lg A.q.n * (κ₁ + 1) + 1) + P₂.unit A.q.n κ₁ ≤ κ) : let two := buildLegs (srcL K A.q A.I e.term G k ps) (A.q.frame2 e.term ps.size) e.pts
    LayerFixed K A.q A.I A.W e.term G κ κ A.Z₀ k ⟨ps, two.val⟩ ∧ two.cost ≤ P₂.unit A.q.n κ₁ * (e.pts.length + ps.size) := by
  intro two
  have hq := hA.spot
  have ht := hs.takes
  have L := lot_of hq hA.holds e.term.l e.term.w
  rw [← hs.pts] at L
  have sA := matA_same (Z := A.Z₀) hr
  have sB := matB_same (Z := A.Z₀) hr
  rw [← hs.pts] at sA sB
  have nm := names_of hA ht hs.inside
  have nr := names_more hκ₁ (names_read hA ht hs.inside)
  have hF := names_within A.q A.W e.term
  have wA : (A.q.matA A.Z₀ e.term ps).Within 0 ((ps.size : ℤ) - 1) := fun _ _ h => h.1.2
  have wA' : (A.q.matA e.pts e.term ps).Within 0 ((ps.size : ℤ) - 1) := fun _ _ h => h.1.2
  obtain ⟨C, hC⟩ := exists_prod (M := A.q.matA A.Z₀ e.term ps) hF
  obtain ⟨D, hD⟩ := exists_prod (M := A.q.matB e.pts e.term ps) wA'
  have tw := ht.low; have := ht.top; have := ht.right; have := ht.left; have := ht.mark; have := ht.site
  have hh := heights_read (q := A.q) (t := e.term) ps κ₁
  obtain ⟨c1, ⟨c2, c3⟩, -⟩ := h₂ A.q.n κ₁ e.pts A.q.x₀ A.q.x₁ e.term.v (A.q.frame2 e.term ps.size) (mark ps) (A.W.on A.q e.term) A.W.lo A.I.wt A.I.low _ _ _ L.sorted L.heights
    L.size hr.marks ⟨hq.names, ⟨ht.site, by simp only [Spot.frame2]; omega⟩, ⟨by simp only [Spot.frame2]; omega, by simp only [Spot.frame2]; omega⟩, by simp only [Spot.frame2]; omega⟩
    nm nr ha hb hh C D (prod_same sA.symm hC) hD
  have p0 : (A.q.frame2 e.term ps.size).p0 ≤ (A.q.frame2 e.term ps.size).p1 := by simp only [Spot.frame2]; omega
  have H := leg_family (a := A.q.x₀) (b := A.q.x₁) hA.holds.sorted hr.marks p0 nm hh
  have H2 : Family2 (A.q.frame2 e.term ps.size) (A.q.matB A.Z₀ e.term ps) _ := leg_family2 (v := e.term.v) hA.holds.sorted hr.marks
  have R := leg_reads (Z := A.Z₀) (v := e.term.v) (n := A.q.n) (B := A.q.frame2 e.term ps.size) hr.marks p0 (by simp only [Spot.frame2]; omega) nr (reads_same sA le_rfl ha)
    (reads_same sB le_rfl hb) hh
  have U := fun z => (up_does (n := A.q.n) (B := A.q.frame2 e.term ps.size) hr.marks p0 (by simp only [Spot.frame2]; omega) hh z).1
  have up : Sel.upTo (A.q.frame2 e.term ps.size) (fun p => return (ps.getD p.toNat (0, 0)).2) = upOf ps := rfl
  have r1 : Right (srcL K A.q A.I e.term G k ps).src1 (A.q.frame2 e.term ps.size).one two.val.one (A.W.on A.q e.term) (A.q.matA A.Z₀ e.term ps) (P₂.unit A.q.n κ₁) :=
    right_same sA le_rfl c2
  have U0 : 0 ≤ upOf ps e.term.l := (U e.term.l).1
  refine ⟨⟨⟨h0, hn⟩, hr.marks, U0, ⟨by rw [← up]; exact H, ⟨hq.names, ht.site, (by omega : e.term.h - e.term.l ≤ (A.q.n : ℤ)), ?_⟩, ?_, le_rfl, right_same sA (by omega) c2⟩, C, _,
    hC, ⟨second_family H H2 (fun z _ _ => U z) hC, ⟨hq.names, p0, ?_, ?_⟩, ?_, le_rfl, right_same sB (by omega) c3⟩⟩, c1.trans (Nat.mul_le_mul_left _ ?_)⟩
  · change (ps.size : ℤ) - 1 - upOf ps e.term.l ≤ A.q.n; omega
  · rw [← up]; exact src_more (by omega) R.one
  · change (ps.size : ℤ) - 1 - 0 ≤ A.q.n; omega
  · change e.term.w - max e.term.v (mark ps 0).2 ≤ A.q.n; omega
  · exact src_more (by omega) (second_reads H (fun z _ _ => U z) hC ht.site R r1)
  · simp only [Spot.frame2]; omega

end RangeLIS.BelowHalf.Piece
