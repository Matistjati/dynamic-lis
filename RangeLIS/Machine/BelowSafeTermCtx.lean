import RangeLIS.Machine.BelowSafeCell

/-!
# A query of the n^(4/9) structure fits into words: the three contexts of a term

A term of a small piece has one selector if it is short, and two for each layer if it is high: sites to marks (`ctxA`), marks to terminals (`ctxB`, whose weights are the maxima of the first). `InkOk`: what is assumed about the weights
of the names and the numbers of the piece; `TermOk`: about what the term has from the installation. From these, all three contexts are selectors in the sense of `SelOk` (`ctxS_ok`, `ctxA_ok`, `ctxB_ok`), with the same bounds
`W + M₀` and `M₀`, and computing them is safe (`legs_safe`).

`InkOk` and `TermOk` are definitions. That they hold for an installed piece is not said here.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask

open RangeLIS RangeLIS.BelowHalf RangeLIS.Steps
open BlocksSafe (Far Top far_top far_pos)
open RangeLIS.BelowHalf.Dual (first_near)
open C.RangeLIS.BelowHalf

variable {σ : Setting} {Y V W M₀ : ℤ} {k : ℕ}
variable {σs σl : Type} {K : Piece.Inner σs σl} {q : Piece.Spot} {I : Piece.Ink} {D : Doms σs σl} {I0 : ℤ → ℤ → Prop} {I1 : ℤ → Prop}

/-- **The weights** `I` for names up to `Y`: safe, and at most `W`; and the numbers of the piece `q`. -/
structure InkOk (Y W : ℤ) (q : Piece.Spot) (I : Piece.Ink) (I0 : ℤ → ℤ → Prop) (I1 : ℤ → Prop) : Prop where
  size : ∀ i z, |(I.wt i z).val| ≤ W
  wt : ∀ i z, |i| ≤ Y → |z| ≤ Y + 2 → I0 i z
  low : ∀ i, |i| ≤ Y → I1 i
  names : |q.n0| ≤ Y ∧ |q.n1| ≤ Y
  last : |q.b| ≤ Y
  grid : (q.n : ℤ) ≤ Y

/-- **A term**, with what it has from the installation. -/
structure TermOk (σ : Setting) (K : Piece.Inner σs σl) (q : Piece.Spot) (D : Doms σs σl) (Y V M₀ : ℤ) (t : Term) (B : Piece.Birth σs σl) : Prop where
  small : Piece.BirthSmall K q B M₀ Y
  near : Piece.BirthNear Y B
  eyes : Eyes σ K q D V B.2
  layers : ∀ Ls, B.1 = .high Ls → (Ls.size : ℤ) ≤ V
  thin : Piece.BirthThin (2 * Y + 3) B
  inside : t.In Y
  below : t.Near Y

/-- The domain of the first mark at a height or above. -/
abbrev UpDom (σ : Setting) (ps : Array WaveLIS.Point) (a : ℤ) : Prop :=
  C.DynLIS.CubeBlock.K3.first.Safe σ 0 ((ps.size : ℤ) - 1) (fun p => do let y ← pure (ps.getD p.toNat (0, 0)).2; pure (decide (a ≤ y))) fun _ => True

section Doms

variable (σ K q D)

/-- The domains of the three readers of the index `G`. -/
abbrev DomS (G : Piece.TermGeo σs σl) (z x : ℤ) : Prop := Piece.TermGeo.eyeS.Safe σ σs σl K q G z x D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4
abbrev DomA (G : Piece.TermGeo σs σl) (j : ℕ) (z p : ℤ) : Prop := Piece.TermGeo.eyeA.Safe σ σs σl K q G j z p D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4
abbrev DomB (G : Piece.TermGeo σs σl) (j : ℕ) (p x : ℤ) : Prop := Piece.TermGeo.eyeB.Safe σ σs σl K q G j p x D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4

end Doms

variable {t : Term} {B : Piece.Birth σs σl}

theorem mark_near {ps : Array WaveLIS.Point} (hY : 0 ≤ Y) (h : ∀ p ∈ ps, |p.1| ≤ Y ∧ |p.2| ≤ Y) (j : ℕ) : |(ps.getD j (0, 0)).2| ≤ Y := by
  rw [Array.getD_eq_getD_getElem?]
  cases e : ps[j]? with
  | none => simpa using hY
  | some x => exact (h x (Array.mem_of_getElem? e)).2

theorem up_safe (R : Space σ Y V) {ps : Array WaveLIS.Point} (h : (ps.size : ℤ) ≤ Y) (a : ℤ) : UpDom σ ps a := by
  have := R.one; have := R.le
  exact R.first (by simp; omega) (by rw [abs_le]; omega) fun _ _ _ => trivial

theorem up_near {ps : Array WaveLIS.Point} (hY : 1 ≤ Y) (h : (ps.size : ℤ) ≤ Y) (p : ℤ → Steps Bool) : |(DynLIS.CubeBlock.K3.first 0 ((ps.size : ℤ) - 1) p).val| ≤ Y + 2 := by
  have := first_near p 0 ((ps.size : ℤ) - 1); rw [abs_le]; omega

variable (R : Space σ Y V) (hI : InkOk Y W q I I0 I1) (h : TermOk σ K q D Y V M₀ t B)
include R hI h

omit R in
/-- **A short term.** -/
theorem ctxS_ok {T : Sel.Tree} (hT : B.1 = .short T) :
    SelOk Y (W + M₀) M₀ (Piece.ctxS K q I t B.2 T).S (Piece.ctxS K q I t B.2 T).B (Piece.ctxS K q I t B.2 T).T I0 I1 (fun a b => True → DomS σ K q D B.2 a b) (fun _ => True) where
  small := Piece.ctxS_small hI.size h.small h.below T
  frame := by
    obtain ⟨t1, t2, t3, t4⟩ := h.inside
    refine ⟨hI.names.1, hI.names.2, t1, t2, t4, fun z hz => ?_⟩
    change |max t.v z| ≤ Y + 2
    exact abs_max_le_max_abs_abs.trans (max_le (t3.trans (by omega)) hz)
  tree := h.near.short T hT
  thin := h.thin.short T hT
  safe := ⟨hI.wt, hI.low, fun z x _ _ => h.eyes.s z x, fun _ _ => trivial⟩

variable {Ls : Array (Option Piece.LayerSt)} {j : ℕ} {L : Piece.LayerSt} (hL : B.1 = .high Ls) (hj : Ls.getD j none = some L)
include hL hj

/-- **Sites to marks.** -/
theorem ctxA_ok : SelOk Y (W + M₀) M₀ (Piece.ctxA K q I t B.2 j L).S (Piece.ctxA K q I t B.2 j L).B (Piece.ctxA K q I t B.2 j L).T I0 I1 (fun a b => True → DomA σ K q D B.2 j a b) (UpDom σ L.ps) := by
  have hY := R.one
  have l := h.near.high Ls hL j L hj
  have s := l.size
  obtain ⟨t1, t2, t3, t4⟩ := h.inside
  exact ⟨(Piece.layers hI.size h.small h.below hL hj).1.1, ⟨hI.names.1, hI.names.2, t1, t2, by change |(L.ps.size : ℤ) - 1| ≤ Y; rw [abs_le]; omega, fun z _ => up_near hY s _⟩, l.one, (h.thin.high Ls hL j L hj).1,
    ⟨hI.wt, hI.low, fun z x _ _ => h.eyes.a j z x, fun z _ => up_safe R s z⟩⟩

variable (hV : Piece.cap W M₀ Y ≤ V)
include hV

/-- **Marks to terminals.** The weights are maxima of the first selector. -/
theorem ctxB_ok : SelOk Y (W + M₀) M₀ (Piece.ctxB K q I t B.2 j L).S (Piece.ctxB K q I t B.2 j L).B (Piece.ctxB K q I t B.2 j L).T
    (fun a b => True → Sel.Tree.best.Safe σ (Piece.srcL K q I t B.2 j L.ps).src1 (q.frame2 t L.ps.size).one L.two.one a b (q.frame2 t L.ps.size).s0 (q.frame2 t L.ps.size).s1 I0 I1
      (fun a b => True → DomA σ K q D B.2 j a b) (UpDom σ L.ps))
    (fun a => Sel.Layer.low2.Safe σ (Piece.srcL K q I t B.2 j L.ps) (q.frame2 t L.ps.size) a I0 I1 (fun a b => True → DomA σ K q D B.2 j a b) (UpDom σ L.ps) (fun a b => True → DomB σ K q D B.2 j a b) (fun _ => True))
    (fun a b => True → DomB σ K q D B.2 j a b) (fun _ => True) := by
  have hY := R.one
  have hY' := R.le
  have l := h.near.high Ls hL j L hj
  have s := l.size
  have a := ctxA_ok R hI h hL hj
  have far := far_pos (σ := σ); have val := R.val
  have w0 := (abs_nonneg _).trans (hI.size 0 0)
  have m0 := (abs_nonneg _).trans (h.small.short 0 0)
  have r : W + M₀ + M₀ ≤ V := by unfold Piece.cap Sel.Seed.bound at hV; omega
  obtain ⟨t1, t2, t3, t4⟩ := h.inside
  have s' : |(L.ps.size : ℤ) - 1| ≤ Y := by rw [abs_le]; omega
  refine ⟨(Piece.layers hI.size h.small h.below hL hj).2.1, ⟨hI.names.1, hI.names.2, by change |(0 : ℤ)| ≤ Y; simp; omega, s', t4, fun z _ => ?_⟩, l.two, (h.thin.high Ls hL j L hj).2, ⟨fun i z hi _ _ => ?_, fun i hi => ⟨hI.low i hi, ?_, ?_⟩, fun z x hz _ => ?_, fun _ _ => trivial⟩⟩
  · change |max t.v (L.ps.getD z.toNat (0, 0)).2| ≤ Y + 2
    exact abs_max_le_max_abs_abs.trans (max_le (t3.trans (by omega)) ((mark_near (by omega) l.marks _).trans (by omega)))
  · exact best_ok R a r hi z _ _
  · rintro _ rfl _; exact up_safe R s _
  · rintro _ rfl _
    change σ.fits ((L.ps.size : ℤ) - 1 + 1) = true
    exact R.fits (by rw [abs_le]; omega)
  · exact h.eyes.b j z x (hz.trans (by omega))

omit hI hV in
/-- The marks of a layer can be counted. -/
theorem legs_safe (f : Piece.TermGeo σs σl) : Piece.ctxA.Safe σ σs σl K q I t f j L D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4 I0 I1 ∧ Piece.ctxB.Safe σ σs σl K q I t f j L D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4 I0 I1 := by
  have hY := R.one; have hY' := R.le
  have s := (h.near.high Ls hL j L hj).size
  have : σ.fits ((L.ps.size : ℤ) - 1) = true := R.fits (by rw [abs_le]; omega)
  exact ⟨⟨this, this⟩, this, this, this⟩

end RangeLIS.Machine.Below.Ask
