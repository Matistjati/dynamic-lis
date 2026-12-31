import RangeLIS.Curve.HMax
import RangeLIS.Curve.PDefs
import RangeLIS.Curve.RView

/-!
# H1, the product-mask lemma

**Paper:** `sec:ordered-task`.

"one signed mask in one factor of a product with increasing differences changes the product by one signed mask of the same sign."

The product of `PASSAGE` P1: `prod l U M i j = max_{l_i ≤ x ≤ j} (U(i,x) + M(x,j))`; the inputs `U` live on a `Shape` (the name `i` on `l_i ≤ x`), the transfer `M` on `wedge d stop`, the pairs `d ≤ x ≤ j`.

| text (H1, proof) | here |
|---|---|
| "At a gaining pair every optimizer of the higher state uses the mask (integrality)" | in `gain_mask`, `uses` |
| "Take the least one at the earlier pair and the greatest one at the later pair. Any optimizer at an intermediate pair lies between them" | in `gain_mask`, `up`, `down` |
| the domains: "output feasibility is a suffix in the terminal"; "the higher name's clip is at most the earlier maximizing site"; "the later site's first feasible column is at most the earlier column" | hypothesis `dom` of `gain_mask`, proved in `Edit.first` and `Edit.last` from the mask itself |
| "For a negative step exchange the two states" | `OneStep.first`, `OneStep.last` |
| "Values have increasing differences by composition" | `prod_rising` |

Only the **higher** state needs increasing differences in a single step.  `Path.prod`: a path of `k` steps of the inputs and one of `m` steps of the transfer give a path of `k + m` steps of the product, and every matrix on it has increasing differences.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed Edit)
open RangeLIS.Curve.High (mx Best First le_mx mx_mem mx_le best_iff exists_first mx_congr)

/-- The pairs `d ≤ x ≤ j < stop`. -/
def wedge (d stop : ℤ) : Shape := ⟨d, stop, stop, fun x => x⟩

/-- The lower ends are at least `d` and do not decrease. -/
structure Clip (S : Shape) (d : ℤ) : Prop where
  low : ∀ i, S.Row i → d ≤ S.adm i
  mono : ∀ i i', S.Row i → S.Row i' → i ≤ i' → S.adm i ≤ S.adm i'

/-- `max_{l_i ≤ x ≤ j} (U(i,x) + M(x,j))`. -/
def prod (l : ℤ → ℤ) (U M : Mat) : Mat := fun i j => mx (l i) j fun x => U i x + M x j

variable {S : Shape} {d : ℤ} {U U' M M' : Mat} {A : ℤ → ℤ → Prop}

theorem feas_wedge {c x j : ℤ} : (wedge d c).Feas x j ↔ d ≤ x ∧ x ≤ j ∧ j < c := by
  unfold Shape.Feas Shape.Row wedge
  simp only
  constructor
  · rintro ⟨⟨h1, _⟩, h3, h4⟩; exact ⟨h1, h3, h4⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, h2, h3⟩

theorem Clip.pair (hS : Clip S d) {i x j : ℤ} (h : S.Feas i j) (h1 : S.adm i ≤ x) (h2 : x ≤ j) : (wedge d S.stop).Feas x j :=
  feas_wedge.2 ⟨(hS.low i h.1).trans h1, h2, h.2.2⟩

/-- The greatest winner. -/
theorem exists_last {lo hi : ℤ} (h : lo ≤ hi) (f : ℤ → ℤ) : ∃ x, Best lo hi f x ∧ ∀ y, Best lo hi f y → y ≤ x := by
  obtain ⟨x, h1, h2, e⟩ := mx_mem (f := f) h
  have ne : ((Finset.Icc lo hi).filter fun x => f x = mx lo hi f).Nonempty := ⟨x, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, e.symm⟩⟩
  have m := Finset.max'_mem _ ne
  rw [Finset.mem_filter, Finset.mem_Icc] at m
  exact ⟨_, best_iff.2 m, fun y hy => Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 hy.1, hy.eq⟩)⟩

/-- **The core of the lemma**, for any goals `L ≤ H ≤ L + 1`.  `L i j x`: what the name `i` gets at the site `x` for the exit `j` in the lower state, `H` in the higher one; `R i j x`: the site uses the mask. -/
theorem gain_mask (mono : ∀ i i', S.Row i → S.Row i' → i ≤ i' → S.adm i ≤ S.adm i') {L H : ℤ → ℤ → ℤ → ℤ} {R : ℤ → ℤ → ℤ → Prop}
    (gain : ∀ i j x, S.Feas i j → S.adm i ≤ x → x ≤ j → R i j x → H i j x = L i j x + 1) (same : ∀ i j x, S.Feas i j → S.adm i ≤ x → x ≤ j → ¬ R i j x → H i j x = L i j x)
    (conv : ∀ i p i' j q j' x y x', R i j x → R i' j' x' → i ≤ p → p ≤ i' → j ≤ q → q ≤ j' → x ≤ y → y ≤ x' → R p q y)
    (dom : ∀ i i' j j' x x', R i j x → R i' j' x' → i ≤ i' → j ≤ j' → x ≤ x' → x ≤ j → S.adm i' ≤ x' → S.adm i' ≤ j)
    (cross : ∀ i p j q x y, S.Feas i j → S.Feas p q → i ≤ p → j ≤ q → S.adm p ≤ y → y ≤ x → x ≤ j → H i j x + H p q y ≤ H i j y + H p q x) :
    ∃ A, Edit S (fun i j => mx (S.adm i) j (L i j)) (fun i j => mx (S.adm i) j (H i j)) A := by
  classical
  have le : ∀ i j, S.Feas i j → mx (S.adm i) j (L i j) ≤ mx (S.adm i) j (H i j) ∧ mx (S.adm i) j (H i j) ≤ mx (S.adm i) j (L i j) + 1 := fun i j f => by
    refine ⟨mx_le f.2.1 fun x h1 h2 => ?_, mx_le f.2.1 fun x h1 h2 => ?_⟩
    · have a := le_mx (f := H i j) h1 h2
      by_cases r : R i j x
      · have := gain i j x f h1 h2 r; omega
      · have := same i j x f h1 h2 r; omega
    · have a := le_mx (f := L i j) h1 h2
      by_cases r : R i j x
      · have := gain i j x f h1 h2 r; omega
      · have := same i j x f h1 h2 r; omega
  have uses : ∀ i j, S.Feas i j → mx (S.adm i) j (H i j) = mx (S.adm i) j (L i j) + 1 → ∀ x, Best (S.adm i) j (H i j) x → R i j x := fun i j f e x hx => by
    by_contra r
    have := same i j x f hx.1.1 hx.1.2 r
    have := le_mx (f := L i j) hx.1.1 hx.1.2
    have := hx.eq
    omega
  refine ⟨fun i j => S.Feas i j ∧ mx (S.adm i) j (H i j) = mx (S.adm i) j (L i j) + 1, fun _ _ h => h.1, ?_, fun i j h => h.2, fun i j f h => ?_⟩
  · rintro i i' j j' p q ⟨f, e⟩ ⟨f', e'⟩ ip pi' jq qj'
    obtain ⟨x, hx⟩ := exists_first f.2.1 (H i j)
    obtain ⟨x', hx', gx'⟩ := exists_last f'.2.1 (H i' j')
    have r := uses i j f e x hx.1
    have r' := uses i' j' f' e' x' hx'
    have xx' : x ≤ x' := by
      by_contra c
      have c : x' < x := not_le.1 c
      have k := cross i i' j j' x x' f f' (ip.trans pi') (jq.trans qj') hx'.1.1 c.le hx.1.1.2
      have m := mono i i' f.1 f'.1 (ip.trans pi')
      have a := hx.1.2 x' (m.trans hx'.1.1) (c.le.trans hx.1.1.2)
      have b := hx'.2 x (hx'.1.1.trans c.le) (hx.1.1.2.trans (jq.trans qj'))
      have : x ≤ x' := hx.2 x' ⟨⟨m.trans hx'.1.1, c.le.trans hx.1.1.2⟩, fun y y1 y2 => (hx.1.2 y y1 y2).trans (by omega)⟩
      omega
    have rowp : S.Row p := ⟨f.1.1.trans ip, lt_of_le_of_lt pi' f'.1.2⟩
    have mp := mono p i' rowp f'.1 pi'
    have dm := dom i i' j j' x x' r r' (ip.trans pi') (jq.trans qj') xx' hx.1.1.2 hx'.1.1
    have fp : S.Feas p q := ⟨rowp, mp.trans (dm.trans jq), lt_of_le_of_lt qj' f'.2.2⟩
    have all : ∀ y, Best (S.adm p) q (H p q) y → R p q y := fun y hy => by
      refine conv i p i' j q j' x y x' r r' ip pi' jq qj' ?_ ?_
      · by_contra c
        have c : y < x := not_le.1 c
        have k := cross i p j q x y f fp ip jq hy.1.1 c.le hx.1.1.2
        have m := mono i p f.1 rowp ip
        have b := hy.2 x (hy.1.1.trans c.le) (hx.1.1.2.trans jq)
        have : x ≤ y := hx.2 y ⟨⟨m.trans hy.1.1, c.le.trans hx.1.1.2⟩, fun z z1 z2 => (hx.1.2 z z1 z2).trans (by omega)⟩
        omega
      · by_contra c
        have c : x' < y := not_le.1 c
        have k := cross p i' q j' y x' fp f' pi' qj' hx'.1.1 c.le hy.1.2
        have b := hy.2 x' (mp.trans hx'.1.1) (c.le.trans hy.1.2)
        have : y ≤ x' := gx' y ⟨⟨hx'.1.1.trans c.le, hy.1.2.trans qj'⟩, fun z z1 z2 => (hx'.2 z z1 z2).trans (by omega)⟩
        omega
    refine ⟨fp, ?_⟩
    obtain ⟨b1, b2⟩ := le p q fp
    by_contra c
    have e0 : mx (S.adm p) q (H p q) = mx (S.adm p) q (L p q) := by omega
    obtain ⟨z, z1, z2, ez⟩ := mx_mem (f := L p q) fp.2.1
    have hz := le_mx (f := H p q) z1 z2
    by_cases rz : R p q z
    · have := gain p q z fp z1 z2 rz; omega
    · have := same p q z fp z1 z2 rz
      exact rz (all z (best_iff.2 ⟨⟨z1, z2⟩, by omega⟩))
  · obtain ⟨b1, b2⟩ := le i j f
    have : ¬ mx (S.adm i) j (H i j) = mx (S.adm i) j (L i j) + 1 := fun e => h ⟨f, e⟩
    omega

/-- The exchange for a product of two factors with increasing differences. -/
theorem prod_cross (hS : Clip S d) (hU : Rising S U) (hM : Rising (wedge d S.stop) M) {i p j q x y : ℤ} (f : S.Feas i j) (f' : S.Feas p q) (ip : i ≤ p) (jq : j ≤ q) (h1 : S.adm p ≤ y) (h2 : y ≤ x) (h3 : x ≤ j) :
    U i x + M x j + (U p y + M y q) ≤ U i y + M y j + (U p x + M x q) := by
  have a := hU i p y x f.1 ip ⟨f'.1, h1, lt_of_le_of_lt (h2.trans h3) f.2.2⟩ h2 (lt_of_le_of_lt h3 f.2.2)
  have g : (wedge d S.stop).Feas x j := feas_wedge.2 ⟨(hS.low p f'.1).trans (h1.trans h2), h3, f.2.2⟩
  have b := hM y x j q ⟨(hS.low p f'.1).trans h1, lt_of_le_of_lt (h2.trans h3) f.2.2⟩ h2 g jq f'.2.2
  omega

/-- **One mask in the first factor.** -/
theorem _root_.RangeLIS.BelowHalf.Meet.Edit.first (hS : Clip S d) (hU' : Rising S U') (hM : Rising (wedge d S.stop) M) (h : Edit S U U' A) : ∃ B, Edit S (prod S.adm U M) (prod S.adm U' M) B := by
  refine gain_mask (R := fun i _ x => A i x) hS.mono (fun i j x _ _ _ r => ?_) (fun i j x f h1 h2 r => ?_) (fun i p i' _ _ _ x y x' r r' h1 h2 _ _ h5 h6 => h.box i i' x x' p y r r' h1 h2 h5 h6)
    (fun i i' j j' x x' r r' h1 _ h3 h4 _ => ?_) fun i p j q x y f f' h1 h2 h3 h4 h5 => prod_cross hS hU' hM f f' h1 h2 h3 h4 h5
  · rw [h.gain i x r]; ring
  · rw [h.same i x ⟨f.1, h1, lt_of_le_of_lt h2 f.2.2⟩ r]
  · exact (h.sub i' x (h.box i i' x x' i' x r r' h1 le_rfl le_rfl h3)).2.1.trans h4

/-- **One mask in the last factor.** -/
theorem _root_.RangeLIS.BelowHalf.Meet.Edit.last (hS : Clip S d) (hU : Rising S U) (hM' : Rising (wedge d S.stop) M') (h : Edit (wedge d S.stop) M M' A) : ∃ B, Edit S (prod S.adm U M) (prod S.adm U M') B := by
  refine gain_mask (R := fun _ j x => A x j) hS.mono (fun i j x _ _ _ r => ?_) (fun i j x f h1 h2 r => ?_) (fun _ _ _ j q j' x y x' r r' _ _ h3 h4 h5 h6 => h.box x x' j j' y q r r' h5 h6 h3 h4)
    (fun i i' j j' x x' r r' _ h2 h3 _ h5 => ?_) fun i p j q x y f f' h1 h2 h3 h4 h5 => prod_cross hS hU hM' f f' h1 h2 h3 h4 h5
  · rw [h.gain x j r]; ring
  · rw [h.same x j (hS.pair f h1 h2) r]
  · exact h5.trans (feas_wedge.1 (h.sub x' j (h.box x x' j j' x' j r r' h3 le_rfl le_rfl h2))).2.1

/-- "Values have increasing differences by composition", on the domains of P1. -/
theorem prod_rising (hS : Clip S d) (hU : Rising S U) (hM : Rising (wedge d S.stop) M) : Rising S (prod S.adm U M) := fun s t j k rs st ft jk hk => by
  have m := hS.mono s t rs ft.1 st
  have fsk : S.adm s ≤ k := m.trans (ft.2.1.trans jk)
  obtain ⟨x, x1, x2, e⟩ := mx_mem (f := fun x => U s x + M x k) fsk
  obtain ⟨y, y1, y2, e'⟩ := mx_mem (f := fun x => U t x + M x j) ft.2.1
  unfold prod
  rw [e, e']
  rcases le_total x y with q | q
  · have a := hM x y j k ⟨(hS.low s rs).trans x1, lt_of_le_of_lt (q.trans y2) ft.2.2⟩ q (hS.pair ft y1 y2) jk hk
    have b := le_mx (f := fun x => U s x + M x j) x1 (q.trans y2)
    have c := le_mx (f := fun x => U t x + M x k) y1 (y2.trans jk)
    omega
  · have a := hU s t y x rs st ⟨ft.1, y1, by omega⟩ q (by omega)
    have b := le_mx (f := fun x => U s x + M x j) (m.trans y1) y2
    have c := le_mx (f := fun x => U t x + M x k) (y1.trans q) x2
    omega

theorem _root_.RangeLIS.Curve.OneStep.first (hS : Clip S d) (hU : Rising S U) (hU' : Rising S U') (hM : Rising (wedge d S.stop) M) (h : OneStep S U U') : OneStep S (prod S.adm U M) (prod S.adm U' M) := by
  obtain ⟨A, h | h⟩ := h
  · obtain ⟨B, hB⟩ := h.first hS hU' hM; exact ⟨B, Or.inl hB⟩
  · obtain ⟨B, hB⟩ := h.first hS hU hM; exact ⟨B, Or.inr hB⟩

theorem _root_.RangeLIS.Curve.OneStep.last (hS : Clip S d) (hU : Rising S U) (hM : Rising (wedge d S.stop) M) (hM' : Rising (wedge d S.stop) M') (h : OneStep (wedge d S.stop) M M') : OneStep S (prod S.adm U M) (prod S.adm U M') := by
  obtain ⟨A, h | h⟩ := h
  · obtain ⟨B, hB⟩ := h.last hS hU hM'; exact ⟨B, Or.inl hB⟩
  · obtain ⟨B, hB⟩ := h.last hS hU hM; exact ⟨B, Or.inr hB⟩

theorem _root_.RangeLIS.Curve.Path.first {k : ℕ} (hS : Clip S d) (hM : Rising (wedge d S.stop) M) (h : Path S k U U') : Path S k (prod S.adm U M) (prod S.adm U' M) := by
  induction h with
  | refl h => exact .refl (prod_rising hS h hM)
  | step p o r ih => exact .step ih (o.first hS p.rising.2 r hM) (prod_rising hS r hM)

theorem _root_.RangeLIS.Curve.Path.last {k : ℕ} (hS : Clip S d) (hU : Rising S U) (h : Path (wedge d S.stop) k M M') : Path S k (prod S.adm U M) (prod S.adm U M') := by
  induction h with
  | refl h => exact .refl (prod_rising hS hU h)
  | step p o r ih => exact .step ih (o.last hS hU p.rising.2 r) (prod_rising hS hU r)

/-- **The product along two paths**: first the inputs change with the old transfer, then the transfer with the new inputs. -/
theorem _root_.RangeLIS.Curve.Path.prod {k m : ℕ} (hS : Clip S d) (h : Path S k U U') (h' : Path (wedge d S.stop) m M M') : Path S (k + m) (prod S.adm U M) (prod S.adm U' M') :=
  (h.first hS h'.rising.1).trans (h'.last hS h.rising.2)

end RangeLIS.Curve.Low
