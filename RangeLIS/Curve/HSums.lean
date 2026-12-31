import RangeLIS.Curve.HChain

/-!
# Letter H, masks 2: the changes of a layer along an ordered list (H1, H4)

**Paper:** `thm:ordered-maxima`, `sec:ordered-task`, `lem:star`.

* `first_leg`: the first legs change by `k` signed masks, the weights stay: variation at most `2k` in all.
* `second_leg`: the same for the second legs, at the terminals of the requests.
* `one_step`: the weights change by one signed mask on an interval of rows, the first legs stay: at most `2`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.BelowHalf.Meet (Rising Mat Shape Boxed Edit)

variable {l : List Seg}

theorem sumL_swap {α β : Type} {l : List α} {r : List β} {f : α → β → ℕ} : (sumL l fun x => sumL r fun y => f x y) = sumL r fun y => sumL l fun x => f x y := by
  induction l with
  | nil => simp only [sumL_nil]; rw [sumL_const, Nat.mul_zero]
  | cons a l ih => simp only [sumL_cons]; rw [sumL_add, ih]

/-- The change of a weighted maximum over the window of a segment. -/
abbrev Seg.dif (q : Seg) (h h' : ℤ → ℤ → ℤ → ℤ) (p : ℤ) : ℤ := mx q.s0 q.s1 (fun x => h' q.i x p) - mx q.s0 q.s1 fun x => h q.i x p

/-- All its internal variations. -/
abbrev swing (l : List Seg) (h h' : ℤ → ℤ → ℤ → ℤ) : ℕ := sumL l fun q => vary (q.dif h h') q.lo q.hi

theorem swing_symm (h h' : ℤ → ℤ → ℤ → ℤ) : swing l h h' = swing l h' h :=
  sumL_congr fun q _ => by rw [← vary_neg]; exact vary_congr fun p _ _ => by unfold Seg.dif; ring

theorem swing_trans (h h' h'' : ℤ → ℤ → ℤ → ℤ) : swing l h h'' ≤ swing l h h' + swing l h' h'' := by
  unfold swing
  rw [← sumL_add]
  refine sumL_le fun q _ => ?_
  rw [vary_congr (g := fun p => q.dif h h' p + q.dif h' h'' p) fun p _ _ => by unfold Seg.dif; ring]
  exact vary_add

theorem swing_self (h : ℤ → ℤ → ℤ → ℤ) : swing l h h = 0 := by
  unfold swing
  rw [sumL_congr (g := fun _ => 0) fun q _ => vary_flat (c := 0) fun p _ _ => by unfold Seg.dif; ring, sumL_const, Nat.mul_zero]

theorem Gain.swing {P Δ : ℤ → ℤ → ℤ → Prop} {h h' : ℤ → ℤ → ℤ → ℤ} (H : Gain P h h' Δ) (o : l.Pairwise Seg.Le) (ok : ∀ q ∈ l, q.s0 ≤ q.s1 ∧ q.lo ≤ q.hi ∧ ∀ x p, q.s0 ≤ x → x ≤ q.s1 → q.lo ≤ p → p ≤ q.hi → P q.i x p) : swing l h h' ≤ 2 :=
  H.sum o ok

theorem mx_add {s0 s1 c : ℤ} {f g : ℤ → ℤ} (s : s0 ≤ s1) (e : ∀ x, s0 ≤ x → x ≤ s1 → g x = f x + c) : mx s0 s1 g = mx s0 s1 f + c := by
  refine le_antisymm (mx_le s fun x x1 x2 => by rw [e x x1 x2]; have := le_mx (f := f) x1 x2; omega) ?_
  have : mx s0 s1 f ≤ mx s0 s1 g - c := mx_le s fun x x1 x2 => by have := le_mx (f := g) x1 x2; rw [e x x1 x2] at this; omega
  omega

/-- The entries of a full matrix. -/
theorem feas_full {a b c d i j : ℤ} : (full a b c d).Feas i j ↔ (a ≤ i ∧ i ≤ b) ∧ c ≤ j ∧ j ≤ d := by
  unfold full Shape.Feas Shape.Row
  dsimp only
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h1, by omega⟩, h3, by omega⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h1, by omega⟩, h3, by omega⟩

/-- The rows `u … v` of a shape. -/
def rowsOf (S : Shape) (u v : ℤ) : Shape := ⟨u, v + 1, S.stop, S.adm⟩

section legs

variable {b x0 x1 p0 p1 z0 z1 d e : ℤ} {f : Mat} {j : ℤ → ℤ}

/-- **The first legs**: "first changing weights and then legs … For the latter use H1 throughout, with the actual ordered input family fixed. This costs `2c`". -/
theorem first_leg (hf : Rising (full 0 (b - 1) d e) f) (hd : d ≤ x0) (he : x1 ≤ e) (o : l.Pairwise Seg.Le) (ok : ∀ q ∈ l, (0 ≤ q.i ∧ q.i < b) ∧ (x0 ≤ q.s0 ∧ q.s0 ≤ q.s1 ∧ q.s1 ≤ x1) ∧ p0 ≤ q.lo ∧ q.lo ≤ q.hi ∧ q.hi ≤ p1)
    {k : ℕ} {M M' : Mat} (h : Path (full x0 x1 p0 p1) k M M') : swing l (fun i x p => f i x + M x p) (fun i x p => f i x + M' x p) ≤ 2 * k := by
  induction h with
  | refl _ => rw [swing_self]
  | @step k M M' M'' h1 h2 h3 ih =>
    have r' : Rising (full x0 x1 p0 p1) M' := by cases h1 <;> assumption
    have one : ∀ {N N' : Mat} {A : ℤ → ℤ → Prop}, Edit (full x0 x1 p0 p1) N N' A → Rising (full x0 x1 p0 p1) N' → swing l (fun i x p => f i x + N x p) (fun i x p => f i x + N' x p) ≤ 2 := by
      intro N N' A hE hR
      have H : Gain (fun i x p => (0 ≤ i ∧ i < b) ∧ (x0 ≤ x ∧ x ≤ x1) ∧ p0 ≤ p ∧ p ≤ p1) (fun i x p => f i x + N x p) (fun i x p => f i x + N' x p) fun _ x p => A x p := by
        constructor
        · intro i x p _ a; rw [hE.gain x p a]; ring
        · intro i x p a a'; rw [hE.same x p (feas_full.2 a.2) a']
        · intro i x p i' x' p' i'' x'' p'' _ _ _ a a' _ _ u1 u2 u3 u4
          exact hE.box x x' p p' x'' p'' a a' u1 u2 u3 u4
        · intro i i' x x' p p' a1 a2 a3 a4 i1 i2 i3
          have u := Rising.use hf a1.1.1 i1 (by omega : i' ≤ b - 1) (by omega : d ≤ x) i2 (by omega)
          have v := Rising.use hR a1.2.1.1 i2 a2.2.1.2 a1.2.2.1 i3 a3.2.2.2
          omega
      refine H.swing o fun q hq => ?_
      obtain ⟨o1, o2, o3⟩ := ok q hq
      exact ⟨o2.2.1, o3.2.1, fun x p u1 u2 u3 u4 => ⟨o1, ⟨by omega, by omega⟩, by omega, by omega⟩⟩
    have : swing l (fun i x p => f i x + M' x p) (fun i x p => f i x + M'' x p) ≤ 2 := by
      obtain ⟨A, hA | hA⟩ := h2
      · exact one hA h3
      · rw [swing_symm]; exact one hA r'
    have := swing_trans (l := l) (fun i x p => f i x + M x p) (fun i x p => f i x + M' x p) fun i x p => f i x + M'' x p
    omega

/-- **The second legs**: "The `E_i` use the leg masks and cost at most `2c` on a layer". -/
theorem second_leg (o : l.Pairwise Seg.Le) (hj : ∀ q ∈ l, ∀ q' ∈ l, q.i ≤ q'.i → j q.i ≤ j q'.i) (ok : ∀ q ∈ l, (z0 ≤ j q.i ∧ j q.i ≤ z1) ∧ p0 ≤ q.lo ∧ q.lo ≤ q.hi ∧ q.hi ≤ p1)
    {k : ℕ} {M M' : Mat} (h : Path (full p0 p1 z0 z1) k M M') : sumL l (fun q => vary (fun p => M' p (j q.i) - M p (j q.i)) q.lo q.hi) ≤ 2 * k := by
  induction h with
  | refl _ =>
    rw [sumL_congr (g := fun _ => 0) fun q _ => vary_flat (c := 0) fun p _ _ => sub_self _, sumL_const, Nat.mul_zero]
  | @step k M M' M'' h1 h2 h3 ih =>
    have one : ∀ {N N' : Mat} {A : ℤ → ℤ → Prop}, Edit (full p0 p1 z0 z1) N N' A → sumL l (fun q => vary (fun p => N' p (j q.i) - N p (j q.i)) q.lo q.hi) ≤ 2 := by
      intro N N' A hE
      rw [sumL_congr (g := fun q : Seg => vary (chi fun p => A p (j q.i)) q.lo q.hi) fun q hq => vary_congr fun p u1 u2 => ?_]
      · refine chain_two o (fun q _ p p' p'' _ h2 h3 _ g g' => hE.box p p'' _ _ p' _ g g' h2 h3 le_rfl le_rfl) (fun q hq q' hq' r p p' u1 u2 u3 u4 g g' => ⟨fun p'' v1 v2 => ?_, fun p'' v1 v2 => ?_⟩) fun q hq z hz q' hq' r r' p p' u1 u2 u3 u4 g g' p'' v1 v2 => ?_
        · exact hE.box p p' _ _ p'' _ g g' v1 (by have := r.2.2; omega) le_rfl (hj q hq q' hq' r.1)
        · exact hE.box p p' _ _ p'' _ g g' (by have := r.2.2; omega) v2 (hj q hq q' hq' r.1) le_rfl
        · exact hE.box p p' _ _ p'' _ g g' (by have := r.2.2; omega) (by have := r'.2.2; omega) (hj q hq z hz r.1) (hj z hz q' hq' r'.1)
      · obtain ⟨o1, o2⟩ := ok q hq
        by_cases a : A p (j q.i)
        · rw [chi_pos (B := fun p => A p (j q.i)) a, hE.gain _ _ a]; ring
        · rw [chi_neg (B := fun p => A p (j q.i)) a, hE.same _ _ (feas_full.2 ⟨⟨by omega, by omega⟩, o1⟩) a]; ring
    have b : sumL l (fun q => vary (fun p => M'' p (j q.i) - M' p (j q.i)) q.lo q.hi) ≤ 2 := by
      obtain ⟨A, hA | hA⟩ := h2
      · exact one hA
      · refine le_trans (le_of_eq (sumL_congr fun q _ => ?_)) (one hA)
        rw [← vary_neg]; exact vary_congr fun p _ _ => by ring
    have c : sumL l (fun q => vary (fun p => M'' p (j q.i) - M p (j q.i)) q.lo q.hi) ≤ sumL l (fun q => vary (fun p => M' p (j q.i) - M p (j q.i)) q.lo q.hi) + sumL l fun q => vary (fun p => M'' p (j q.i) - M' p (j q.i)) q.lo q.hi := by
      rw [← sumL_add]
      refine sumL_le fun q _ => ?_
      rw [vary_congr (g := fun p => (M' p (j q.i) - M p (j q.i)) + (M'' p (j q.i) - M' p (j q.i))) fun p _ _ => by ring]
      exact vary_add
    omega

/-- **One step of the weights**, on the rows `u … v` of a domain with lower clips: "the same proof at fixed `A⁰`". -/
theorem one_step {S : Shape} {A : Mat} (hA : Rising (full x0 x1 p0 p1) A) {u v : ℤ} {N N' : Mat} (hs : OneStep (rowsOf S u v) N N') (hN : Rising S N) (hN' : Rising S N')
    (o : l.Pairwise Seg.Le) (ok : ∀ q ∈ l, (u ≤ q.i ∧ q.i ≤ v) ∧ S.Row q.i ∧ (S.adm q.i ≤ q.s0 ∧ q.s1 < S.stop) ∧ (x0 ≤ q.s0 ∧ q.s0 ≤ q.s1 ∧ q.s1 ≤ x1) ∧ p0 ≤ q.lo ∧ q.lo ≤ q.hi ∧ q.hi ≤ p1) :
    swing l (fun i x p => N i x + A x p) (fun i x p => N' i x + A x p) ≤ 2 := by
  have one : ∀ {N N' : Mat} {D : ℤ → ℤ → Prop}, Edit (rowsOf S u v) N N' D → Rising S N' → swing l (fun i x p => N i x + A x p) (fun i x p => N' i x + A x p) ≤ 2 := by
    intro N N' D hE hR
    have fe : ∀ {i x}, u ≤ i → i ≤ v → S.adm i ≤ x → x < S.stop → (rowsOf S u v).Feas i x := fun h1 h2 h3 h4 => ⟨⟨h1, by show _ < v + 1; omega⟩, h3, h4⟩
    have H : Gain (fun i x p => (u ≤ i ∧ i ≤ v) ∧ S.Row i ∧ (S.adm i ≤ x ∧ x < S.stop) ∧ (x0 ≤ x ∧ x ≤ x1) ∧ p0 ≤ p ∧ p ≤ p1) (fun i x p => N i x + A x p) (fun i x p => N' i x + A x p) fun i x _ => D i x := by
      constructor
      · intro i x p _ a; rw [hE.gain i x a]; ring
      · intro i x p a a'; rw [hE.same i x (fe a.1.1 a.1.2 a.2.2.1.1 a.2.2.1.2) a']
      · intro i x p i' x' p' i'' x'' p'' _ _ _ a a' w1 w2 w3 w4 _ _
        exact hE.box i i' x x' i'' x'' a a' w1 w2 w3 w4
      · intro i i' x x' p p' a1 a2 a3 a4 i1 i2 i3
        have w := hR i i' x x' a1.2.1 i1 ⟨a3.2.1, a3.2.2.1⟩ i2 a2.2.2.1.2
        have w' := Rising.use hA a1.2.2.2.1.1 i2 a2.2.2.2.1.2 a1.2.2.2.2.1 i3 a3.2.2.2.2.2
        omega
    refine H.swing o fun q hq => ?_
    · obtain ⟨o1, o2, o3, o4, o5⟩ := ok q hq
      exact ⟨o4.2.1, o5.2.1, fun x p w1 w2 w3 w4 => ⟨o1, o2, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩⟩
  obtain ⟨D, hD | hD⟩ := hs
  · exact one hD hN'
  · rw [swing_symm]; exact one hD hN

end legs

end RangeLIS.Curve.High
