import RangeLIS.Curve.LTextCost
import RangeLIS.Curve.RSwapParts
import RangeLIS.Curve.RJRepair

/-!
# The text word for word, §10: **`lem_new_maxima`** (lem:new-maxima), **`lem_joint`** (lem:joint)

**Paper:** `lem:new-maxima`, `lem:joint`.

The situation of lem:new-maxima: "`σ, σ'` ordered scores with all pairs feasible, `ω, ω'` weights, `g, g'` the maxima", and (eq:diff) `D(s,z) = ω'(s) - ω(s) + σ'(s,z) - σ(s,z)` = `change ω ω' σ σ'`, "a sum of at most `k` signed patches, with a screen that flags `≲ k + P` boxes and with values on ordered points, both of the price `P`": `Priced`.  The live maximum is any `Solver` whose version `s` belongs to the weights `ω`: maxima with the least and the greatest best row, and changes by one on intervals, for `≲ 1` each (lem:live).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape Rising Top Wins)
open DynLIS.CubeOuter (Price lg)

/-- Values and a screen of `D` with the price `p` and `≲ k + p` flags. -/
def Priced (Q : Screen) (S : Shape) (D : Mat) (l k p : ℕ) : Prop := Q.Good S D l (l * (k + p)) (l * p)

/-- The sum of the prices: `u (m + k + φ + ρ + 1) ≲ 1 + m + k + p`. -/
theorem sum_le (n a u x m k p : ℕ) (hu : u ≤ L n ^ x) : u * (m + k + L n ^ a * (k + p) + L n ^ a * p + 1) ≤ L n ^ (x + a + 1) * (1 + m + k + p) := by
  have w := one_le_pow n a
  have six := six_le n
  calc _ ≤ L n ^ x * (L n ^ a * 3 * (1 + m + k + p)) := Nat.mul_le_mul hu (by nlinarith [Nat.mul_le_mul_right (m + k + 1) w])
    _ = L n ^ x * L n ^ a * 3 * (1 + m + k + p) := by ring
    _ ≤ L n ^ x * L n ^ a * L n * (1 + m + k + p) := by gcongr; omega
    _ = _ := by rw [pow_succ, pow_add]

/-- **lem:new-maxima (a).**  "For `ℓ` columns one finds `g'(z)` and the least and the greatest best row in `≲ 1 + ℓ + k + P` time."

One call for the least (`top = false`) and one for the greatest best rows. -/
theorem lem_new_maxima_a (a : ℕ) : ∃ b, ∀ (σt : Type) (n k p : ℕ) (X : Axes) (O : Solver σt) (Q : Screen) (I : σt → (ℤ → ℤ) → Prop) (σ σ' : Mat) (ω ω' g' : ℤ → ℤ) (s : σt) (zs : List ℤ),
    X.Good n → O.Good X.shape σ (L n ^ a) I → I s ω → Rising X.shape σ → Rising X.shape σ' → Top X.shape ω' σ' g' → Priced Q X.shape (change ω ω' σ σ') (L n ^ a) k p → Masks X.shape k (change ω ω' σ σ') →
    (∀ z ∈ zs, X.shape.Col z) → zs.Pairwise (· ≤ ·) → ∀ top, let r := pointsT O Q X s top zs
      List.Forall₂ (fun z x => x.1 = g' z ∧ Extreme top {s | Wins X.shape ω' σ' g' s z} x.2) zs r.val ∧ r.cost ≤ L n ^ b * (1 + zs.length + k + p) := by
  obtain ⟨P, hP⟩ := pointsGood
  refine ⟨P.c + P.e + a + 1 + a + 1, ?_⟩
  intro σt n k p X O Q I σ σ' ω ω' g' s zs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 top
  obtain ⟨r1, r2⟩ := hP σt n _ _ _ k X O Q I σ σ' ω ω' g' s zs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 top
  exact ⟨r1, r2.trans (sum_le n a _ _ zs.length k p (unit_le (a := a) P (lg_le_L n) le_rfl))⟩

/-- **lem:new-maxima (b).**  "If one can get from `ω + σ` to `ω' + σ'` by `k` signed patches such that all states between are ordered, then `g' - g` has variation at most `2k`, and it is found by runs in `≲ 1 + k + P` time." -/
theorem lem_new_maxima_b (a : ℕ) : ∃ b, ∀ (σt : Type) (n k p : ℕ) (X : Axes) (O : Solver σt) (Q : Screen) (I : σt → (ℤ → ℤ) → Prop) (σ σ' : Mat) (ω ω' g g' : ℤ → ℤ) (s : σt),
    X.Good n → O.Good X.shape σ (L n ^ a) I → I s ω → Top X.shape ω σ g → Top X.shape ω' σ' g' → Priced Q X.shape (change ω ω' σ σ') (L n ^ a) k p → Path X.shape k (weighted ω σ) (weighted ω' σ') →
    vary (fun z => g' z - g z) X.c₀ X.c₁ ≤ 2 * k ∧ let r := runsT O Q X s
      Runs (fun z => g' z - g z) X.c₀ X.c₁ r.val ∧ r.cost ≤ L n ^ b * (1 + k + p) := by
  obtain ⟨P, hP⟩ := runsGood
  refine ⟨P.c + P.e + a + 1 + a + 1, ?_⟩
  intro σt n k p X O Q I σ σ' ω ω' g g' s h1 h2 h3 h4 h5 h6 h7
  obtain ⟨r1, -, r2⟩ := hP σt n _ _ _ k X O Q I σ σ' ω ω' g g' s h1 h2 h3 h4 h5 h6 h7
  refine ⟨top_vary h1.rows.1 h1.cols.1 h7 h4 h5, r1, r2.trans ?_⟩
  have := sum_le n a _ _ 0 k p (unit_le (a := a) P (lg_le_L n) (le_refl (L n ^ a)))
  simpa only [Nat.zero_add, Nat.add_zero] using this

/-- **lem:new-maxima (c).**  "Let several such tasks be given on the boxes of one ordered list of length `ℓ'`, each with its own weights, scores and live maximum.  Let the difference (eq:diff) of each task be the restriction of the same `D` to its box, and in the case of (b) let the `k` patches also be the same for all boxes, in the same order.  Then all of them together take `≲ 1 + ℓ' + ℓ + k + P` time, where `ℓ` is the number of all columns asked in (a), and the variations of all functions `g' - g` together are at most `4k`."

**Here the scores `σ`, `σ'` of all tasks are the same**, and each task has its own weights `ω x`.  A task is `x.1 : Job`, with its box and its live maximum; `x.2` are its columns. -/
theorem lem_new_maxima_c (a : ℕ) : ∃ b, ∀ (σt : Type) (n k p d : ℕ) (S : Shape) (σ σ' : Mat) (Q : Screen) (ω g g' : Job σt → ℤ → ℤ), d ≤ lg n + 1 → Priced Q S (fun s z => σ' s z - σ s z) (L n ^ a) k p →
    (∀ js : List (Job σt × List ℤ), Rising S σ → Rising S σ' → Masks S k (fun s z => σ' s z - σ s z) → js.Pairwise (fun x y => x.1.Before y.1) →
      (∀ x ∈ js, x.1.Good S σ (L n ^ a) d (ω x.1) ∧ Top x.1.shape (ω x.1) σ' (g' x.1) ∧ (∀ z ∈ x.2, x.1.shape.Col z) ∧ x.2.Pairwise (· ≤ ·)) → ∀ top, let r := manyPointsT Q d top js
        List.Forall₂ (fun x A => List.Forall₂ (fun z y => y.1 = g' x.1 z ∧ Extreme top {s | Wins x.1.shape (ω x.1) σ' (g' x.1) s z} y.2) x.2 A) js r.val ∧
          r.cost ≤ L n ^ b * (1 + (js.length + (js.map fun x => x.2.length).sum) + k + p)) ∧
    (∀ js : List (Job σt), Path S k σ σ' → js.Pairwise (fun J J' => J.Before J' ∧ J.id ≠ J'.id) →
      (∀ J ∈ js, J.Good S σ (L n ^ a) d (ω J) ∧ Top J.shape (ω J) σ (g J) ∧ Top J.shape (ω J) σ' (g' J)) →
      (js.map fun J => vary (fun z => g' J z - g J z) J.c₀ J.c₁).sum ≤ 4 * k ∧ let r := manyRunsT Q d js
        List.Forall₂ (fun J R => Runs (fun z => g' J z - g J z) J.c₀ J.c₁ R) js r.val ∧ r.cost ≤ L n ^ b * (1 + js.length + k + p)) := by
  obtain ⟨P, hP⟩ := manyPointsGood
  obtain ⟨P', hP'⟩ := manyRunsGood
  refine ⟨(P.c + P.e + a + 1 + a + 1) + (P'.c + P'.e + a + 1 + a + 1), ?_⟩
  intro σt n k p d S σ σ' Q ω g g' hd hQ
  refine ⟨fun js h1 h2 h3 h4 h5 top => ?_, fun js h1 h2 h3 => ⟨?_, ?_⟩⟩
  · obtain ⟨r1, r2⟩ := hP σt n _ _ _ k d S σ σ' Q ω g' js hd h1 h2 hQ h3 h4 h5 top
    exact ⟨r1, r2.trans ((sum_le n a _ _ (js.length + (js.map fun x => x.2.length).sum) k p (unit_le (a := a) P (lg_le_L n) le_rfl)).trans (Nat.mul_le_mul_right _ (pow_mono n (by omega))))⟩
  · refine (jobs_vary (G := g) (G' := g') (b := ω) h1 (h2.imp fun h => h.1) (fun J hJ => (h3 J hJ).1.box) (fun J hJ => (h3 J hJ).2.1) fun J hJ => (h3 J hJ).2.2).trans ?_
    calc 2 * k * min 2 js.length ≤ 2 * k * 2 := Nat.mul_le_mul_left _ (min_le_left _ _)
      _ = 4 * k := by ring
  · obtain ⟨r1, -, r2⟩ := hP' σt n _ _ _ k d S σ σ' Q ω g g' js hd hQ h1 h2 h3
    exact ⟨r1, r2.trans ((sum_le n a _ _ js.length k p (unit_le (a := a) P' (lg_le_L n) le_rfl)).trans (Nat.mul_le_mul_right _ (pow_mono n (by omega))))⟩

/-- **lem:joint (Restricted selectors under changes).**  "Let an ordered family of `N` inputs `ω_i` and scores `σ` be given with a selector as in lem:shared.  Let the family and the scores change to `ω'_i` and `σ'`, which can be read directly and are ordered again.  Suppose that the change of the weights is given as `e` steps, each by one on an interval of rows for a single input, and that the change of the scores is given as `e'` steps, each by one on an interval of rows for a single column.  Then in `≲ 1 + e + e'` time one gets a selector for the new state.  The old one can still be read.  The lemma can be used again for the new state.  For this the weights and scores of the first state, for which the selector of lem:shared was built, must stay readable.  The time does not depend on `N` or on the numbers of rows and columns."

`C` is the first selector, for `ω₀`, `σ₀`.  A state is a tree `J` with `J.Is …`: the empty one is right for the first state; every right one answers questions; from a right one `jointSetT` makes a right one for the next state (`J` is an argument and stays).  `X.i`: inputs, `X.x`: rows, `X.p`: columns.  A step `(i, x, y, v)` may have any height `v`. -/
theorem lem_joint (a : ℕ) : ∃ b, ∀ (n : ℕ) (X : Slab) (C : Pick) (ω₀ σ₀ : Mat), X.Good n → C.Good X ω₀ σ₀ (L n ^ a) → Rising X.left ω₀ → Rising X.right σ₀ →
    Sw.Is C X ω₀ σ₀ ω₀ σ₀ .nil X.x₀ X.x₁ ∧
    ∀ (J : Sw) (ω σ : Mat) (rf ra : Entry), J.Is C X ω₀ σ₀ ω σ X.x₀ X.x₁ → Rising X.left ω → Rising X.right σ → rf.Reads X.left ω (L n ^ a) → ra.Reads X.right σ (L n ^ a) →
      (∀ i z s t, X.Asks i z s t → let r := jointAskT C X rf ra J i z s t
        IsLeast (Winners s t fun x => ω i x + σ x z) r.val.2.1 ∧ IsGreatest (Winners s t fun x => ω i x + σ x z) r.val.2.2 ∧ r.val.1 = ω i r.val.2.1 + σ r.val.2.1 z ∧ r.cost ≤ L n ^ b) ∧
      ∀ (ω' σ' : Mat) (rf' ra' : Entry) (U V : List Shift), (∀ u ∈ U, X.i₀ ≤ u.1 ∧ u.1 ≤ X.i₁) → (∀ v ∈ V, X.p₀ ≤ v.1 ∧ v.1 ≤ X.p₁) → Rising X.left ω' → Rising X.right σ' →
        rf'.Reads X.left ω' (L n ^ a) → ra'.Reads X.right σ' (L n ^ a) → (∀ i x, X.left.Feas i x → ω' i x = ω i x + nameLine U i x) → (∀ x z, X.right.Feas x z → σ' x z = σ x z + nameLine V z x) →
        let r := jointSetT C X rf' ra' J U V
        r.val.Is C X ω₀ σ₀ ω' σ' X.x₀ X.x₁ ∧ r.cost ≤ L n ^ b * (1 + U.length + V.length) := by
  obtain ⟨P, hP⟩ := jointGood
  refine ⟨P.c + P.e + a + 1, fun n X C ω₀ σ₀ h1 h2 h3 h4 => ?_⟩
  have u : P.unit n (L n ^ a) ≤ L n ^ (P.c + P.e + a + 1) := unit_le (a := a) P (lg_le_L n) le_rfl
  obtain ⟨s0, s1⟩ := hP n _ X C ω₀ σ₀ h1 h2 h3 h4
  refine ⟨s0, fun J ω σ rf ra j1 j2 j3 j4 j5 => ?_⟩
  obtain ⟨q, c⟩ := s1 J ω σ rf ra j1 j2 j3 j4 j5
  refine ⟨fun i z s t hx => ?_, fun ω' σ' rf' ra' U V v1 v2 v3 v4 v5 v6 v7 v8 => ?_⟩
  · obtain ⟨q1, q2, q3, q4⟩ := q i z s t hx
    exact ⟨q1, q2, q3, q4.trans u⟩
  · obtain ⟨c1, c2⟩ := c ω' σ' rf' ra' U V v1 v2 v3 v4 v5 v6 v7 v8
    exact ⟨c1, c2.trans (Nat.mul_le_mul u (by omega))⟩

end RangeLIS.Curve.Text
