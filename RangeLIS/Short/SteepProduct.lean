import RangeLIS.Short.Steep
import RangeLIS.Curve.LTextProduct
import RangeLIS.Curve.RView
import RangeLIS.Curve.HMax

/-!
# The short proof, §11.1, last paragraph: products when all pairs are feasible

"For all pairs feasible, lem:product-patch says: *products of ordered families with ordered scores are ordered, least and greatest best rows do not decrease along an ordered list, and a patch of one factor gives a patch of the product, or no change*."

`Axis`: the names `i₀ … i₁`, the rows `r₀ … r₁`, the columns `c₀ … c₁`, none of them empty.  `Product X F σ g`: `F` is an ordered family, `σ` are ordered scores and `g i z = max_s (F i s + σ s z)`.
`Best X F σ g i z s`: the row `s` is a best row of `(i,z)`; `First …`: the least one; `Last …`: the greatest one.

* `Product.rising`, `First.le`, `Last.le`: the first two claims (`lem_product_patch`).
* `product_step_left`, `product_step_right`: the third one; `joined_path`, `product_masks`: `k` patches of `F` and `m` patches of `σ` are `k + m` patches of `g`, through ordered states.  (A sequence in which patches of `F` and `σ` alternate is no other hypothesis: any ordered family goes with any ordered scores, so one can first change `F` and then `σ`.)
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed Edit Top Wins)
open RangeLIS.BelowHalf (Dual.exists_top)

/-- Names, rows, columns. -/
structure Axis where
  (i₀ i₁ r₀ r₁ c₀ c₁ : ℤ)

namespace Axis

/-- No axis is empty. -/
structure Ok (X : Axis) : Prop where
  names : X.i₀ ≤ X.i₁
  rows : X.r₀ ≤ X.r₁
  cols : X.c₀ ≤ X.c₁

/-- The pairs (name, row). -/
def left (X : Axis) : Shape := full X.i₀ X.i₁ X.r₀ X.r₁
/-- The pairs (row, column). -/
def right (X : Axis) : Shape := full X.r₀ X.r₁ X.c₀ X.c₁
/-- The pairs (name, column). -/
def both (X : Axis) : Shape := full X.i₀ X.i₁ X.c₀ X.c₁

/-- `(i,z)` is a pair of the product. -/
def Has (X : Axis) (i z : ℤ) : Prop := (X.i₀ ≤ i ∧ i ≤ X.i₁) ∧ X.c₀ ≤ z ∧ z ≤ X.c₁

end Axis

/-- `F` is an ordered family of weights, `σ` are ordered scores, and `g i z = max_s (F i s + σ s z)`. -/
structure Product (X : Axis) (F σ g : Mat) : Prop where
  family : Rising X.left F
  scores : Rising X.right σ
  top : ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → Top X.right (F i) σ (g i)

/-- `s` is a best row of `(i,z)`. -/
def Best (X : Axis) (F σ g : Mat) (i z s : ℤ) : Prop := Wins X.right (F i) σ (g i) s z

/-- `s` is the least best row of `(i,z)`. -/
def First (X : Axis) (F σ g : Mat) (i z s : ℤ) : Prop := IsLeast {s | Best X F σ g i z s} s

/-- `s` is the greatest best row of `(i,z)`. -/
def Last (X : Axis) (F σ g : Mat) (i z s : ℤ) : Prop := IsGreatest {s | Best X F σ g i z s} s

variable {X : Axis} {F F' σ σ' g g' : Mat} {i i' z z' s s' : ℤ}

theorem best_iff : Best X F σ g i z s ↔ ((X.r₀ ≤ s ∧ s ≤ X.r₁) ∧ X.c₀ ≤ z ∧ z ≤ X.c₁) ∧ F i s + σ s z = g i z := by
  unfold Best Wins Axis.right; rw [feas_full]

namespace Product

theorem le (h : Product X F σ g) (p : X.Has i z) (hs : X.r₀ ≤ s ∧ s ≤ X.r₁) : F i s + σ s z ≤ g i z :=
  (h.top i p.1.1 p.1.2).le s z (feas_full.2 ⟨hs, p.2⟩)

theorem hit (h : Product X F σ g) (p : X.Has i z) : ∃ s, Best X F σ g i z s := (h.top i p.1.1 p.1.2).hit z (col_full.2 p.2)

theorem first (h : Product X F σ g) (p : X.Has i z) : ∃ s, First X F σ g i z s := by
  obtain ⟨s, hs⟩ := h.hit p
  have q := (best_iff.1 hs).1.1
  exact exists_extreme (q.1.trans q.2) (p.2.1.trans p.2.2) (h.top i p.1.1 p.1.2) false p.2

theorem last (h : Product X F σ g) (p : X.Has i z) : ∃ s, Last X F σ g i z s := by
  obtain ⟨s, hs⟩ := h.hit p
  have q := (best_iff.1 hs).1.1
  exact exists_extreme (q.1.trans q.2) (p.2.1.trans p.2.2) (h.top i p.1.1 p.1.2) true p.2

/-- (eq:exchange): two best rows in the wrong order are both best for both pairs. -/
theorem exchange (h : Product X F σ g) (p : X.Has i z) (p' : X.Has i' z') (hi : i ≤ i') (hz : z ≤ z') (hs : s' < s) (b : Best X F σ g i z s) (b' : Best X F σ g i' z' s') :
    Best X F σ g i z s' ∧ Best X F σ g i' z' s := by
  have q := best_iff.1 b
  have q' := best_iff.1 b'
  have e1 := rising_full.1 h.family i i' s' s p.1.1 hi p'.1.2 q'.1.1.1 hs.le q.1.1.2
  have e2 := rising_full.1 h.scores s' s z z' q'.1.1.1 hs.le q.1.1.2 p.2.1 hz p'.2.2
  have l1 := h.le p q'.1.1
  have l2 := h.le p' q.1.1
  exact ⟨best_iff.2 ⟨⟨q'.1.1, p.2⟩, by omega⟩, best_iff.2 ⟨⟨q.1.1, p'.2⟩, by omega⟩⟩

end Product

/-- **"Least best rows do not decrease along an ordered list."** -/
theorem First.le (h : Product X F σ g) (p : X.Has i z) (p' : X.Has i' z') (hi : i ≤ i') (hz : z ≤ z') (a : First X F σ g i z s) (b : Best X F σ g i' z' s') : s ≤ s' := by
  by_contra c
  exact c (a.2 (h.exchange p p' hi hz (not_le.1 c) a.1 b).1)

/-- **"Greatest best rows do not decrease along an ordered list."** -/
theorem Last.le (h : Product X F σ g) (p : X.Has i z) (p' : X.Has i' z') (hi : i ≤ i') (hz : z ≤ z') (a : Best X F σ g i z s) (b : Last X F σ g i' z' s') : s ≤ s' := by
  by_contra c
  exact c (b.2 (h.exchange p p' hi hz (not_le.1 c) a b.1).2)

/-- **"Products of ordered families with ordered scores are ordered."** -/
theorem Product.rising (h : Product X F σ g) : Rising X.both g := rising_full.2 fun i i' z z' i1 i2 i3 z1 z2 z3 => by
  have p1 : X.Has i z' := ⟨⟨i1, i2.trans i3⟩, z1.trans z2, z3⟩
  have p2 : X.Has i' z := ⟨⟨i1.trans i2, i3⟩, z1, z2.trans z3⟩
  have p3 : X.Has i z := ⟨p1.1, p2.2⟩
  have p4 : X.Has i' z' := ⟨p2.1, p1.2⟩
  obtain ⟨s, b⟩ := h.hit p1
  obtain ⟨s', b'⟩ := h.hit p2
  have q := best_iff.1 b
  have q' := best_iff.1 b'
  rcases le_total s s' with c | c
  · have := rising_full.1 h.scores s s' z z' q.1.1.1 c q'.1.1.2 z1 z2 z3
    have := h.le p3 q.1.1
    have := h.le p4 q'.1.1
    omega
  · have := rising_full.1 h.family i i' s' s i1 i2 i3 q'.1.1.1 c q.1.1.2
    have := h.le p3 q'.1.1
    have := h.le p4 q.1.1
    omega

/-! ### Patches -/

/-- The frame of `lem_product_patch` for the axes. -/
def Axis.text (X : Axis) : Text.Prod := ⟨X.r₀, X.r₁, X.i₀, X.i₁, fun _ => X.r₀, fun _ => X.c₀⟩

theorem text_mono (X : Axis) : X.text.Mono := ⟨fun _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩

open Classical in
/-- The scores continued to the columns behind the last one, and by `0` to the rows that do not exist. -/
noncomputable def clampS (X : Axis) (M : Mat) : Mat := fun s z => if X.r₀ ≤ s ∧ s ≤ X.r₁ then M s (min z X.c₁) else 0

/-- The maxima continued to the columns behind the last one. -/
def clampR (X : Axis) (M : Mat) : Mat := fun i z => M i (min z X.c₁)

theorem text_family (h : Rising X.left F) : X.text.Family F := fun i i' s s' hi hs a _ _ d => by
  have := rising_full.1 h i i' s s' a.1.1 hi d.1.2 a.2.1.1 hs d.2.1.2
  omega

theorem text_scores (hX : X.Ok) (h : Rising X.right σ) : X.text.Scores (clampS X σ) := fun s s' z z' hs hz a (b : X.c₀ ≤ z) => by
  have := hX.cols
  have := rising_full.1 h s s' (min z X.c₁) (min z' X.c₁) a.1 hs a.2 (le_min b this) (min_le_min_right _ hz) (min_le_right _ _)
  unfold clampS
  rw [if_pos ⟨a.1, hs.trans a.2⟩, if_pos ⟨a.1.trans hs, a.2⟩, if_pos ⟨a.1, hs.trans a.2⟩, if_pos ⟨a.1.trans hs, a.2⟩]
  exact this

theorem text_feas (hX : X.Ok) : X.text.Feas i z ↔ (X.i₀ ≤ i ∧ i ≤ X.i₁) ∧ X.c₀ ≤ z :=
  ⟨fun ⟨_, a, b⟩ => ⟨a.1, b⟩, fun h => ⟨X.r₀, ⟨h.1, ⟨le_rfl, hX.rows⟩, le_rfl⟩, h.2⟩⟩

theorem text_max (hX : X.Ok) (h : ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → Top X.right (F i) σ (g i)) : X.text.Max F (clampS X σ) (clampR X g) := fun i z f => by
  obtain ⟨hi, hz⟩ := (text_feas hX).1 f
  have hz : X.c₀ ≤ z := hz
  have hc : X.c₀ ≤ min z X.c₁ ∧ min z X.c₁ ≤ X.c₁ := ⟨le_min hz hX.cols, min_le_right _ _⟩
  constructor
  · obtain ⟨s, f, e⟩ := (h i hi.1 hi.2).hit _ (col_full.2 hc)
    exact ⟨s, ⟨⟨hi, (feas_full.1 f).1, (feas_full.1 f).1.1⟩, hz⟩, by unfold clampS; rw [if_pos (feas_full.1 f).1]; exact e⟩
  · rintro v ⟨s, u, rfl⟩
    unfold clampS; rw [if_pos (show X.r₀ ≤ s ∧ s ≤ X.r₁ from u.1.2.1)]
    exact (h i hi.1 hi.2).le s _ (feas_full.2 ⟨u.1.2.1, hc⟩)

theorem edit_of_text (hX : X.Ok) {B : ℤ → ℤ → Prop} (hB : Boxed B) (h : ∀ i z, X.text.Feas i z → (B i z → clampR X g' i z = clampR X g i z + 1) ∧ (¬B i z → clampR X g' i z = clampR X g i z)) :
    ∃ A, Edit X.both g g' A := by
  have k : ∀ i z, X.both.Feas i z → (B i z → g' i z = g i z + 1) ∧ (¬B i z → g' i z = g i z) := fun i z f => by
    obtain ⟨f1, f2⟩ := feas_full.1 f
    have := h i z ((text_feas hX).2 ⟨f1, f2.1⟩)
    unfold clampR at this
    rwa [min_eq_left f2.2] at this
  refine ⟨fun i z => X.both.Feas i z ∧ B i z, fun _ _ a => a.1, fun i i' z z' x y a b h1 h2 h3 h4 => ⟨feas_full.2 ?_, hB i i' z z' x y a.2 b.2 h1 h2 h3 h4⟩, fun i z a => (k i z a.1).1 a.2, fun i z f a => (k i z f).2 fun b => a ⟨f, b⟩⟩
  have := feas_full.1 a.1
  have := feas_full.1 b.1
  omega

/-- **"A patch of one factor gives a patch of the product"**: of the family. -/
theorem product_step_left (hX : X.Ok) (h : Product X F σ g) (h' : Product X F' σ g') (o : OneStep X.left F F') : OneStep X.both g g' := by
  have key : ∀ {F F' g g' : Mat} {A : ℤ → ℤ → Prop}, Product X F σ g → Product X F' σ g' → Edit X.left F F' A → ∃ B, Edit X.both g g' B := fun {F F' g g' A} h h' e => by
    obtain ⟨-, -, k, -⟩ := Text.lem_product_patch (text_mono X) (text_family h'.family) (text_scores hX h'.scores) (text_max hX h'.top)
    obtain ⟨B, b1, -, b3⟩ := k F (clampR X g) A (text_max hX h.top) e.box (fun i s a => by have := feas_full.1 (e.sub i s a); exact ⟨this.1, this.2, this.2.1⟩) fun i s a =>
      ⟨e.gain i s, e.same i s (feas_full.2 ⟨a.1, a.2.1⟩)⟩
    exact edit_of_text hX b1 b3
  obtain ⟨A, e | e⟩ := o
  · obtain ⟨B, b⟩ := key h h' e; exact ⟨B, Or.inl b⟩
  · obtain ⟨B, b⟩ := key h' h e; exact ⟨B, Or.inr b⟩

/-- **"A patch of one factor gives a patch of the product"**: of the scores. -/
theorem product_step_right (hX : X.Ok) (h : Product X F σ g) (h' : Product X F σ' g') (o : OneStep X.right σ σ') : OneStep X.both g g' := by
  have key : ∀ {σ σ' g g' : Mat} {A : ℤ → ℤ → Prop}, Product X F σ g → Product X F σ' g' → Edit X.right σ σ' A → ∃ B, Edit X.both g g' B := fun {σ σ' g g' A} h h' e => by
    obtain ⟨-, -, -, k⟩ := Text.lem_product_patch (text_mono X) (text_family h'.family) (text_scores hX h'.scores) (text_max hX h'.top)
    have cl : ∀ z, X.c₀ ≤ z → X.c₀ ≤ min z X.c₁ ∧ min z X.c₁ ≤ X.c₁ := fun z hz => ⟨le_min hz hX.cols, min_le_right _ _⟩
    have gain : ∀ s z, X.c₀ ≤ z → ((X.c₀ ≤ z ∧ (X.r₀ ≤ s ∧ s ≤ X.r₁) ∧ A s (min z X.c₁)) → clampS X σ' s z = clampS X σ s z + 1) ∧ (¬(X.c₀ ≤ z ∧ (X.r₀ ≤ s ∧ s ≤ X.r₁) ∧ A s (min z X.c₁)) → clampS X σ' s z = clampS X σ s z) := fun s z hz => by
      unfold clampS
      by_cases hs : X.r₀ ≤ s ∧ s ≤ X.r₁
      · rw [if_pos hs, if_pos hs]
        exact ⟨fun a => e.gain _ _ a.2.2, fun a => e.same _ _ (feas_full.2 ⟨hs, cl z hz⟩) fun b => a ⟨hz, hs, b⟩⟩
      · rw [if_neg hs, if_neg hs]
        exact ⟨fun a => absurd a.2.1 hs, fun _ => rfl⟩
    obtain ⟨B, b1, -, b3⟩ := k (clampS X σ) (clampR X g) (fun s z => X.c₀ ≤ z ∧ (X.r₀ ≤ s ∧ s ≤ X.r₁) ∧ A s (min z X.c₁)) (text_max hX h.top)
      (fun s t j k x y a b h1 h2 h3 h4 => ⟨a.1.trans h3, by omega, e.box s t _ _ x _ a.2.2 b.2.2 h1 h2 (min_le_min_right _ h3) (min_le_min_right _ h4)⟩) (fun s z a => ⟨a.2.1, a.1⟩) gain
    exact edit_of_text hX b1 b3
  obtain ⟨A, e | e⟩ := o
  · obtain ⟨B, b⟩ := key h h' e; exact ⟨B, Or.inl b⟩
  · obtain ⟨B, b⟩ := key h' h e; exact ⟨B, Or.inr b⟩

/-- The product itself: `max_s (F i s + σ s z)`. -/
noncomputable def joined (X : Axis) (F σ : Mat) : Mat := fun i z => High.mx X.r₀ X.r₁ fun s => F i s + σ s z

theorem joined_product (hX : X.Ok) (hF : Rising X.left F) (hσ : Rising X.right σ) : Product X F σ (joined X F σ) :=
  ⟨hF, hσ, fun i _ _ => ⟨fun s z f => High.le_mx (f := fun s => F i s + σ s z) (feas_full.1 f).1.1 (feas_full.1 f).1.2, fun z hz => by
    obtain ⟨s, h1, h2, e⟩ := High.mx_mem (f := fun s => F i s + σ s z) hX.rows
    exact ⟨s, feas_full.2 ⟨⟨h1, h2⟩, col_full.1 hz⟩, e.symm⟩⟩⟩

/-- Two maxima of the same sums are equal. -/
theorem Product.unique (h : Product X F σ g) (h' : Product X F σ g') (p : X.Has i z) : g i z = g' i z := by
  obtain ⟨s, b⟩ := h.hit p
  obtain ⟨t, c⟩ := h'.hit p
  have b := best_iff.1 b
  have c := best_iff.1 c
  have := h.le p c.1.1
  have := h'.le p b.1.1
  omega

/-- **`k` patches of the family and `m` patches of the scores are `k + m` patches of the product, through ordered states.** -/
theorem joined_path (hX : X.Ok) {k m : ℕ} (pF : Path X.left k F F') (pσ : Path X.right m σ σ') : Path X.both (k + m) (joined X F σ) (joined X F' σ') := by
  have one : Path X.both k (joined X F σ) (joined X F' σ) := by
    have hσ := pσ.rising.1
    clear pσ
    induction pF with
    | refl h => exact .refl (joined_product hX h hσ).rising
    | step p o r ih => exact .step ih (product_step_left hX (joined_product hX p.rising.2 hσ) (joined_product hX r hσ) o) (joined_product hX r hσ).rising
  have hF := pF.rising.2
  clear pF
  induction pσ with
  | refl _ => exact one
  | step p o r ih => exact .step (ih one) (product_step_right hX (joined_product hX hF p.rising.2) (joined_product hX hF r) o) (joined_product hX hF r).rising

/-- The change of the maximum is a sum of `k + m` signed patches in the sense of lem:patch-list. -/
theorem product_masks (hX : X.Ok) {k m : ℕ} (h : Product X F σ g) (h' : Product X F' σ' g') (pF : Path X.left k F F') (pσ : Path X.right m σ σ') : Masks X.both (k + m) fun i z => g' i z - g i z :=
  (joined_path hX pF pσ).masks.congr fun i z f => by
    have p := feas_full.1 f
    rw [h.unique (joined_product hX h.family h.scores) p, h'.unique (joined_product hX h'.family h'.scores) p]

end RangeLIS.Short
