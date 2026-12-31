import RangeLIS.Curve.OLayerGood
import RangeLIS.Curve.TOffer

/-!
# The searches of a term see their matrices only on the rectangle of the term

**Paper:** `lem:opening`.

A capture keeps readers, and the meaning of its versions is stated with the matrices that they give; `Slots` speaks of the legs `Y.A`, `Y.C` of the group.
* `Layered.Fits.move`, `Layered.Is.move`: other matrices with the same entries on the rectangles of the two products.
* `leg_anti`: "inclusion": a later site gives less, on the extended first leg.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open WaveLIS

/-- **"inclusion"** on an extended first leg: a later site gives at most as much. -/
theorem leg_anti {Z : List Point} {a L x y p : ℤ} {mk : ℤ → Point} (hZ : Sorted Z) (hL : 0 ≤ L) (hp : a ≤ (mk p).1) (h : x ≤ y) : legFirst Z a mk L y p ≤ legFirst Z a mk L x p := by
  have m : L * (x - (mk p).2) ≤ L * (y - (mk p).2) := mul_le_mul_of_nonneg_left (by omega) hL
  unfold legFirst
  by_cases h1 : y ≤ (mk p).2
  · rw [ite_eq_left h1, ite_eq_left (h.trans h1)]
    have := score_join hZ (⟨le_rfl, h⟩ : ((a, x) : Point) ≤ (a, y)) (⟨hp, h1⟩ : ((a, y) : Point) ≤ mk p)
    have := score_pos Z (a, x) (a, y)
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : x ≤ (mk p).2
    · rw [ite_eq_left h2]
      have := score_pos Z (a, x) (mk p)
      have : 0 ≤ L * (y - (mk p).2) := mul_nonneg hL (by omega)
      linarith
    · rw [ite_eq_right h2]; linarith

theorem rising_same {r₀ r₁ c₀ c₁ : ℤ} {M M' : Mat} (h : Rising (full r₀ r₁ c₀ c₁) M) (e : ∀ x j, (full r₀ r₁ c₀ c₁).Feas x j → M' x j = M x j) : Rising (full r₀ r₁ c₀ c₁) M' :=
  rising_full.2 fun s t j k h1 h2 h3 h4 h5 h6 => by
    have := rising_full.1 h s t j k h1 h2 h3 h4 h5 h6
    rw [e s k (feas_full.2 (by omega)), e t j (feas_full.2 (by omega)), e s j (feas_full.2 (by omega)), e t k (feas_full.2 (by omega))]; exact this

/-- The initial matrix of a tree of switches matters only at the sites of its node. -/
theorem Sw.Is.start {C : Pick} {X : Slab} {f₀ A₀ A₁ f A : Mat} : ∀ (T : Sw) (x y : ℤ), T.Is C X f₀ A₀ f A x y → x ≤ y → (∀ u p, x ≤ u → u ≤ y → X.p₀ ≤ p → p ≤ X.p₁ → A₁ u p = A₀ u p) → T.Is C X f₀ A₁ f A x y
  | .nil, x, y, h, _, e => fun u v a b c d => ⟨(h u v a b c d).1, fun p p1 p2 => by rw [e u p a b p1 p2, e v p c d p1 p2]; exact (h u v a b c d).2 p p1 p2⟩
  | .node lo hi l r, x, y, ⟨h0, h1, h2, h3⟩, hxy, e =>
    ⟨h0, Sw.Is.start l _ _ h1 (by omega) fun u p a b => e u p a (by omega), Sw.Is.start r _ _ h2 (by omega) fun u p a b => e u p (by omega) b, h3⟩

namespace Low

open RangeLIS.PaperText.Switch (IsTree Data Seam SwT good_congr)
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.Curve.High (mx_congr)

variable {a : Entry} {X : Slab} {A A' C C' : Mat} {s : Vec × Sw} {w : ℤ → ℤ} {T : Layered} {h : ℤ → ℤ} {n κ κ' : ℕ} {W : ℤ}

theorem OneIs.move (k : OneIs a X A s w) (hx : X.x₀ ≤ X.x₁) (e : ∀ x p, X.x₀ ≤ x → x ≤ X.x₁ → X.p₀ ≤ p → p ≤ X.p₁ → A' x p = A x p) : OneIs a X A' s w :=
  ⟨k.shifts, Sw.Is.start _ _ _ (Sw.Is.congr _ _ _ k.tree hx fun u v a b c d => ⟨fun _ _ _ => rfl, fun p p1 p2 => by rw [e u p a b p1 p2, e v p c d p1 p2]⟩) hx e⟩

theorem Drops.move (k : Drops a X A κ) (hκ : κ ≤ κ') (e : ∀ x p, X.right.Feas x p → A' x p = A x p) : Drops a X A' κ' where
  one := k.one
  reads x p f := by obtain ⟨a1, a2⟩ := k.reads x p f; exact ⟨a1.trans (e x p f).symm, a2.trans hκ⟩
  rising := rising_same k.rising e
  anti x y p f f' hxy := by rw [e x p f, e y p f']; exact k.anti x y p f f' hxy

/-- **Other matrices with the same entries.** -/
theorem Layered.Fits.move (f : T.Fits A C h n κ W) (hκ : κ ≤ κ') (eA : ∀ x p, T.slab.right.Feas x p → A' x p = A x p) (eC : ∀ p j, T.right.Feas p j → C' p j = C p j) : T.Fits A' C' h n κ' W where
  slab := f.slab
  ends := f.ends
  drops := f.drops.move hκ eA
  reads p j k := by obtain ⟨a1, a2⟩ := f.reads p j k; exact ⟨a1.trans (eC p j k).symm, a2.trans hκ⟩
  rising := rising_same f.rising eC
  heights p h1 h2 := by obtain ⟨a1, a2⟩ := f.heights p h1 h2; exact ⟨a1, a2.trans hκ⟩
  order := f.order
  low := f.low
  far x p k hx := by
    have k' : T.slab.right.Feas T.x₀ p := feas_full.2 (by have := feas_full.1 k; have := f.slab.sites.1; simp only [Layered.slab, oneSlab] at *; omega)
    rw [eA x p k, eA _ p k']; exact f.far x p k hx
  far' p q j k k' h1 h2 := by
    have u : ∀ {p}, T.right.Feas p j → T.slab.right.Feas T.x₀ p := fun k => feas_full.2 (by have := feas_full.1 k; have := f.slab.sites.1; simp only [Layered.slab, oneSlab] at *; omega)
    rw [eA _ q (u k'), eA _ p (u k), eC p j k, eC q j k']; exact f.far' p q j k k' h1 h2

/-- **A version of a layer** for them. -/
theorem Layered.Is.move {s : Ver} (f : T.Fits A C h n κ W) (eA : ∀ x p, T.slab.right.Feas x p → A' x p = A x p) (eC : ∀ p j, T.right.Feas p j → C' p j = C p j) (k : T.Is A C s w) : T.Is A' C' s w where
  one := k.one.move f.slab.sites.1 fun x p a b c d => eA x p (feas_full.2 ⟨⟨a, b⟩, c, d⟩)
  two := by
    obtain ⟨t, ht, k2⟩ := k.two
    refine ⟨t, ht, ?_⟩
    have D := data (f := f) (k := k.one) (v := Layered.plain) (e := fun _ => 0) (b := T.first A w) plain_reads fun p _ _ => by simp
    have e1 : ∀ p, T.p₀ ≤ p → p ≤ T.p₁ → T.first A' w p = T.first A w p := fun p h1 h2 => mx_congr fun x a b => by rw [eA x p (feas_full.2 ⟨⟨a, b⟩, h1, h2⟩)]
    have hm : 1 ≤ T.marks := by have := f.slab.pivots.1; simp only [Layered.slab, oneSlab] at this; unfold Layered.marks; omega
    have pv : ∀ i : ℕ, i < T.marks → T.p₀ ≤ T.p₀ + i ∧ T.p₀ + i ≤ T.p₁ := fun i hi => by unfold Layered.marks at hi; omega
    have same : ∀ i j : ℕ, i < T.marks → j < T.ends → T.first A' w (T.p₀ + i) + C' (T.p₀ + i) (T.z₀ + j) = T.first A w (T.p₀ + i) + C (T.p₀ + i) (T.z₀ + j) := fun i j hi hj => by
      have a := pv i hi
      rw [e1 _ a.1 a.2, eC _ _ (feas_full.2 ⟨a, by unfold Layered.ends at hj; omega⟩)]
    exact ⟨good_congr D t 0 (T.marks - 1) k2.good (by omega) fun i _ hi ⟨j, hj, _, _, ne⟩ => ne (by rw [same i j (by omega) hj, same (i + 1) j (by omega) hj]), k2.depth⟩

end Low

end RangeLIS.Curve
