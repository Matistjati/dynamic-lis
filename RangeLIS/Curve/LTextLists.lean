import RangeLIS.Curve.LTextCost
import RangeLIS.Curve.RCount

/-!
# The text word for word, §9: **`lem_patch_list`** (a), (b) and **`lem_product_patch`**

**Paper:** `lem:patch-list`.

A *patch* of the pairs of `S` is a set `A` of feasible pairs with (eq:mask): the rectangle between two of its pairs belongs to it (`Boxed A`).  "`D` is a sum of `k` signed patches": `Masks S k D`.  (`OneStep` allows both signs.)
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open RangeLIS.BelowHalf.Meet (Mat Shape Boxed)

/-- The variation along a list of points: "the sum of the absolute differences between neighbours of the list". -/
def along (D : Mat) : List (ℤ × ℤ) → ℕ
  | x :: y :: L => (D y.1 y.2 - D x.1 x.2).natAbs + along D (y :: L)
  | _ => 0

open Classical in
/-- **lem:patch-list (a).**  "A patch contains some but not all feasible pairs of at most two boxes of an ordered list." -/
theorem lem_patch_list_a {S : Shape} {A : ℤ → ℤ → Prop} (hA : Boxed A) (sub : ∀ i z, A i z → S.Feas i z) {bs : List Box} (o : Ordered bs) :
    bs.countP (fun b => decide ((∃ i z, b.Has i z ∧ S.Feas i z ∧ A i z) ∧ ∃ i z, b.Has i z ∧ S.Feas i z ∧ ¬A i z)) ≤ 2 := by
  refine (List.countP_mono_left fun b _ h => ?_).trans (partial_two hA o)
  simp only [decide_eq_true_eq] at h ⊢
  obtain ⟨⟨i, z, a, -, d⟩, i', z', a', -, d'⟩ := h
  exact ⟨⟨i, z, a, d⟩, i', z', a', d'⟩

/-- **lem:patch-list (b), the first sentence.**  "Along an ordered list of points the pairs in a patch are consecutive." -/
theorem lem_patch_list_b {A : ℤ → ℤ → Prop} (hA : Boxed A) {ps : List (ℤ × ℤ)} (o : OrderedPts ps) {i j k : ℕ} (hk : k < ps.length) (ij : i ≤ j) (jk : j ≤ k)
    (h1 : A (ps[i]'(by omega)).1 (ps[i]'(by omega)).2) (h2 : A ps[k].1 ps[k].2) : A (ps[j]'(by omega)).1 (ps[j]'(by omega)).2 := by
  have up : ∀ a b, (ab : a ≤ b) → (hb : b < ps.length) → (ps[a]'(by omega)).1 ≤ ps[b].1 ∧ (ps[a]'(by omega)).2 ≤ ps[b].2 := fun a b ab hb => by
    rcases ab.eq_or_lt with rfl | l
    · exact ⟨le_rfl, le_rfl⟩
    · exact List.pairwise_iff_getElem.1 o a b (by omega) hb l
  exact hA _ _ _ _ _ _ h1 h2 (up i j ij (by omega)).1 (up j k jk hk).1 (up i j ij (by omega)).2 (up j k jk hk).2

open Classical in
/-- One patch and its sign: `1` more at the first pair that uses it if the walk is outside, and `2` in all. -/
theorem along_step {S : Shape} {D D' : Mat} {A : ℤ → ℤ → Prop} {e : ℤ} (hA : Boxed A) (he : e = 1 ∨ e = -1) (h : ∀ p j, S.Feas p j → (A p j → D' p j = D p j + e) ∧ (¬A p j → D' p j = D p j)) :
    ∀ ps : List (ℤ × ℤ), OrderedPts ps → (∀ x ∈ ps, S.Feas x.1 x.2) →
      along D' ps ≤ along D ps + 2 ∧ (∀ x ∈ ps.head?, A x.1 x.2 → along D' ps ≤ along D ps + 1) ∧ ((∀ x ∈ ps, ¬A x.1 x.2) → along D' ps = along D ps)
  | [], _, _ => by simp [along]
  | [x], _, _ => by simp [along]
  | x :: y :: L, o, f => by
    obtain ⟨o1, o2⟩ := List.pairwise_cons.1 o
    obtain ⟨i1, i2, i3⟩ := along_step hA he h (y :: L) o2 fun z hz => f z (List.mem_cons_of_mem _ hz)
    have hx := h x.1 x.2 (f x (by simp))
    have hy := h y.1 y.2 (f y (by simp))
    have hy2 := i2 y (by simp)
    have t : ∀ E : Mat, along E (x :: y :: L) = (E y.1 y.2 - E x.1 x.2).natAbs + along E (y :: L) := fun _ => rfl
    rw [t, t]
    by_cases a : A x.1 x.2
    · have ex := hx.1 a
      by_cases b : A y.1 y.2
      · have ey := hy.1 b
        have := hy2 b
        refine ⟨?_, fun _ _ _ => ?_, fun n => absurd a (n x (by simp))⟩ <;> rcases he with rfl | rfl <;> omega
      · -- behind the patch nothing uses it any more
        have ey := hy.2 b
        have none : ∀ z ∈ y :: L, ¬A z.1 z.2 := fun z hz c => by
          rcases List.mem_cons.1 hz with rfl | hz'
          · exact b c
          · have u := o1 y (by simp)
            have v := (List.pairwise_cons.1 o2).1 z hz'
            exact b (hA _ _ _ _ _ _ a c u.1 v.1 u.2 v.2)
        have := i3 none
        refine ⟨?_, fun _ _ _ => ?_, fun n => absurd a (n x (by simp))⟩ <;> rcases he with rfl | rfl <;> omega
    · have ex := hx.2 a
      refine ⟨?_, fun z hz c => absurd c (by simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz; subst hz; exact a), fun n => ?_⟩
      · by_cases b : A y.1 y.2
        · have ey := hy.1 b
          have := hy2 b
          rcases he with rfl | rfl <;> omega
        · have ey := hy.2 b
          omega
      · have ey := hy.2 (n y (by simp))
        have := i3 fun z hz => n z (List.mem_cons_of_mem _ hz)
        omega

/-- **lem:patch-list (b), the second sentence.**  "So a sum of `k` signed patches has variation at most `2k` along an ordered list of points, also if these points run through several boxes." -/
theorem lem_patch_list_b_sum {S : Shape} {k : ℕ} {D : Mat} (h : Masks S k D) {ps : List (ℤ × ℤ)} (o : OrderedPts ps) (f : ∀ x ∈ ps, S.Feas x.1 x.2) : along D ps ≤ 2 * k := by
  induction h with
  | @zero D h =>
    have : ∀ ps : List (ℤ × ℤ), (∀ x ∈ ps, S.Feas x.1 x.2) → along D ps = 0 := fun ps => by
      induction ps with
      | nil => intro _; rfl
      | cons x L ih =>
        intro g
        cases L with
        | nil => rfl
        | cons y L =>
          have e : along D (x :: y :: L) = (D y.1 y.2 - D x.1 x.2).natAbs + along D (y :: L) := rfl
          rw [e, ih fun z hz => g z (List.mem_cons_of_mem _ hz), h _ _ (g x (by simp)), h _ _ (g y (by simp))]; rfl
    rw [this ps f]
  | step _ s ih =>
    obtain ⟨A, hA, e, he, g⟩ := s.cases
    have := (along_step hA he g ps o f).1
    omega

end RangeLIS.Curve.Text
