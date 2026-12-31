import RangeLIS.Curve.HSums

/-!
# Letter H, masks 3: one request with arbitrary weights (H3, step 2)

**Paper:** `thm:ordered-maxima`, `lem:peak`.

"Start with one scalar and implement the internal jumps of the supplied weight correction on `S_i` by signed unit suffix additions.  Each changes the maximum on one interval of `p` … Its internal variation is at most twice the internal weight variation. … Intermediate weights can be arbitrary integers."
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.BelowHalf.Meet (Rising Mat)

theorem vary_cut {w w' : ℤ → ℤ} {s0 s1 y : ℤ} (h1 : s0 ≤ y) (h2 : y + 1 ≤ s1) (c : ℤ) (a : ∀ x, x ≤ y → w' x = w x) (b : ∀ x, y + 1 ≤ x → w' x = w x - c) (e : (w (y + 1) - w y - c).natAbs + 1 = (w (y + 1) - w y).natAbs) :
    vary w' s0 s1 + 1 = vary w s0 s1 := by
  have one : ∀ u : ℤ → ℤ, vary u s0 s1 = vary u s0 y + (u (y + 1) - u y).natAbs + vary u (y + 1) s1 := fun u => by
    rw [vary_split h1 (by omega : y ≤ s1), vary_split (by omega : y ≤ y + 1) h2, vary_succ le_rfl, vary_self]; omega
  have l : vary w' s0 y = vary w s0 y := vary_congr fun p _ p2 => a p p2
  have r : vary w' (y + 1) s1 = vary w (y + 1) s1 := Finset.sum_congr rfl fun p hp => by
    rw [Finset.mem_Ico] at hp
    rw [b p hp.1, b (p + 1) (by omega)]
    congr 1; ring
  rw [one w', one w, l, r, a y le_rfl, b (y + 1) le_rfl]
  have : w (y + 1) - c - w y = w (y + 1) - w y - c := by ring
  rw [this]
  omega

variable {x0 x1 p0 p1 s0 s1 lo hi : ℤ} {A : Mat} {f : ℤ → ℤ}

/-- A signed unit on a suffix of the sites changes the maximum on one interval of pivots. -/
theorem suffix_two (hA : Rising (full x0 x1 p0 p1) A) (h1 : x0 ≤ s0) (h2 : s0 ≤ s1) (h3 : s1 ≤ x1) (h4 : p0 ≤ lo) (h5 : lo ≤ hi) (h6 : hi ≤ p1) {g g' : ℤ → ℤ} {y : ℤ} (a : ∀ x, x ≤ y → g' x = g x) (b : ∀ x, y + 1 ≤ x → g' x = g x + 1) :
    vary (fun p => mx s0 s1 (fun x => g' x + A x p) - mx s0 s1 fun x => g x + A x p) lo hi ≤ 2 := by
  have H : Gain (fun _ x p => (x0 ≤ x ∧ x ≤ x1) ∧ p0 ≤ p ∧ p ≤ p1) (fun _ x p => g x + A x p) (fun _ x p => g' x + A x p) fun _ x _ => y + 1 ≤ x := by
    constructor
    · intro i x p _ k; rw [b x k]; ring
    · intro i x p _ k; rw [a x (by omega)]
    · intro i x p i' x' p' i'' x'' p'' _ _ _ k k' _ _ u1 u2 _ _; exact k.trans u1
    · intro i i' x x' p p' a1 a2 a3 a4 i1 i2 i3
      have v := Rising.use hA a1.1.1 i2 a2.1.2 a1.2.1 i3 a3.2.2
      omega
  have := H.swing (l := [⟨0, s0, s1, lo, hi⟩]) (List.pairwise_singleton _ _) fun q hq => by
    rw [List.mem_singleton] at hq; subst hq
    exact ⟨h2, h5, fun x p u1 u2 u3 u4 => ⟨⟨h1.trans u1, u2.trans h3⟩, h4.trans u3, u4.trans h6⟩⟩
  unfold swing at this
  rw [sumL_cons, sumL_nil] at this
  exact this

theorem one_row (hA : Rising (full x0 x1 p0 p1) A) (h1 : x0 ≤ s0) (h2 : s0 ≤ s1) (h3 : s1 ≤ x1) (h4 : p0 ≤ lo) (h5 : lo ≤ hi) (h6 : hi ≤ p1) : ∀ (n : ℕ) (g : ℤ → ℤ), vary (fun x => g x - f x) s0 s1 = n →
    vary (fun p => mx s0 s1 (fun x => g x + A x p) - mx s0 s1 fun x => f x + A x p) lo hi ≤ 2 * n
  | 0, g, h => by
    refine le_of_eq (vary_flat (c := g s0 - f s0) fun p _ _ => ?_)
    have := mx_add (f := fun x => f x + A x p) (g := fun x => g x + A x p) (c := g s0 - f s0) h2 fun x x1 x2 => by
      have := flat_of_vary h x1 x2
      omega
    omega
  | n + 1, g, h => by
    have : ∃ y ∈ Finset.Ico s0 s1, (g (y + 1) - f (y + 1) - (g y - f y)).natAbs ≠ 0 := by
      by_contra k
      push_neg at k
      have : vary (fun x => g x - f x) s0 s1 = 0 := Finset.sum_eq_zero k
      omega
    obtain ⟨y, y1, y2⟩ := this
    rw [Finset.mem_Ico] at y1
    have tri : ∀ g' : ℤ → ℤ, vary (fun p => mx s0 s1 (fun x => g x + A x p) - mx s0 s1 fun x => f x + A x p) lo hi ≤ vary (fun p => mx s0 s1 (fun x => g' x + A x p) - mx s0 s1 fun x => f x + A x p) lo hi + vary (fun p => mx s0 s1 (fun x => g x + A x p) - mx s0 s1 fun x => g' x + A x p) lo hi := fun g' => by
      rw [vary_congr (g := fun p => (mx s0 s1 (fun x => g' x + A x p) - mx s0 s1 fun x => f x + A x p) + (mx s0 s1 (fun x => g x + A x p) - mx s0 s1 fun x => g' x + A x p)) fun p _ _ => by ring]
      exact vary_add
    rcases lt_or_gt_of_ne (show g (y + 1) - f (y + 1) ≠ g y - f y by omega) with k | k
    · -- a step down
      let g' : ℤ → ℤ := fun x => if y + 1 ≤ x then g x + 1 else g x
      have e1 : ∀ x, x ≤ y → g' x = g x := fun x hx => if_neg (by omega)
      have e2 : ∀ x, y + 1 ≤ x → g' x = g x + 1 := fun x hx => if_pos hx
      have v := vary_cut (w := fun x => g x - f x) (w' := fun x => g' x - f x) (y := y) (s1 := s1) y1.1 (by omega) (-1) (fun x hx => by rw [e1 x hx]) (fun x hx => by rw [e2 x hx]; ring) (by omega)
      have ih := one_row hA h1 h2 h3 h4 h5 h6 n g' (by omega)
      have s := suffix_two hA h1 h2 h3 h4 h5 h6 e1 e2
      rw [← vary_neg, vary_congr (g := fun p => mx s0 s1 (fun x => g x + A x p) - mx s0 s1 fun x => g' x + A x p) fun p _ _ => by ring] at s
      have := tri g'
      omega
    · let g' : ℤ → ℤ := fun x => if y + 1 ≤ x then g x - 1 else g x
      have e1 : ∀ x, x ≤ y → g' x = g x := fun x hx => if_neg (by omega)
      have e2 : ∀ x, y + 1 ≤ x → g' x = g x - 1 := fun x hx => if_pos hx
      have v := vary_cut (w := fun x => g x - f x) (w' := fun x => g' x - f x) (y := y) (s1 := s1) y1.1 (by omega) 1 (fun x hx => by rw [e1 x hx]) (fun x hx => by rw [e2 x hx]; ring) (by omega)
      have ih := one_row hA h1 h2 h3 h4 h5 h6 n g' (by omega)
      have s := suffix_two hA h1 h2 h3 h4 h5 h6 (g := g') (g' := g) (y := y) (fun x hx => (e1 x hx).symm) fun x hx => by rw [e2 x hx]; ring
      have := tri g'
      omega

end RangeLIS.Curve.High
