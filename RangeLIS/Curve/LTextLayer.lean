import RangeLIS.Curve.LTextCost
import RangeLIS.Curve.RLReweigh
import RangeLIS.Curve.RBirthGood

/-!
# The text word for word, §10: **`lem_layer_solvers`** (lem:layer-solvers)

**Paper:** `lem:layer-solvers`.

"The *solvers* of the layer consist of a restricted selector for the maxima `w_i(p)` of lem:cold (sites as rows, pivots as columns), and for each input a live maximum for `max_p (w_i(p) + β(p,z))`": a `LayerSolver` that is right (`Is`) for the family `ω` and the two legs.  The legs have the extension (eq:steep) with the slope `Ω`: `legFirst Z a mk Ω`, `legSecond Z b mk Ω`.

`K`: what was built at the first date, with its readers; `O`: the matrices of the first date ("must stay readable").  `K.names = N` inputs, `K.marks = W` pivots.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open Steps
open WaveLIS
open RangeLIS.BelowHalf.Meet (Mat Shape Rising)
open RangeLIS.BelowHalf.Sel (Marks MatReads legA legB)
open DynLIS.CubeOuter (Price lg)

/-- The build of (a): the two selectors of lem:cold, and the start of `N` live maxima. -/
def solversT (X : Slab) (z₀ z₁ : ℤ) (rf ra rc : Entry) (h : ℤ → Steps ℤ) (Ω : ℤ) (Z : List Point) : Steps (Birth × LayerSolver) := do
  let K ← legBirthT X z₀ z₁ rf ra rc h Ω Z
  let s ← birthT K
  return (K, s)

/-- **lem:layer-solvers (a).**  "Let the rectangle have `m` points in its span, and let the legs at the reference be read directly.  The solvers are built in `≲ 1 + m + W + N` time."

`Z`: the points; `mk p`: the pivots, with heights that increase; the weights do not decrease with the site and are read directly.  `Ω` is larger than the range of the weights and the number of points. -/
theorem lem_layer_solvers_a (a : ℕ) : ∃ b, ∀ (n : ℕ) (X : Slab) (z₀ z₁ s₀ s₁ Ω : ℤ) (Z : List Point) (mk : ℤ → Point) (ω : Mat) (rf ra rc : Entry) (h : ℤ → Steps ℤ), X.Good n → X.p₁ - X.p₀ < 2 ^ X.d →
    z₀ ≤ z₁ → z₁ - z₀ ≤ n → Sorted Z → (Z.map Prod.snd).Nodup → Z.length ≤ n → Marks s₀ s₁ X.p₀ X.p₁ mk → (∀ p q, X.p₀ ≤ p → p < q → q ≤ X.p₁ → (mk p).2 < (mk q).2) →
    (∀ p, X.p₀ ≤ p → p ≤ X.p₁ → X.x₀ ≤ (mk p).2 ∧ (h p).val = (mk p).2 ∧ (h p).cost ≤ L n ^ a) →
    Rising X.left ω → (∀ i x y, X.left.Feas i x → X.left.Feas i y → x ≤ y → ω i x ≤ ω i y ∧ ω i y - ω i x + Z.length < Ω) → rf.Reads X.left ω (L n ^ a) →
    MatReads ra (L n ^ a) (legA Z s₀ X.x₀ X.x₁ X.p₀ X.p₁ mk) → MatReads rc (L n ^ a) (legB Z s₁ X.p₀ X.p₁ z₀ z₁ mk) →
    let r := solversT X z₀ z₁ rf ra rc h Ω Z
    ∃ O : Origin, O.f = ω ∧ O.A = legFirst Z s₀ mk Ω ∧ O.C = legSecond Z s₁ mk Ω ∧ r.val.1.Good O n (L n ^ b) ∧ r.val.2.Is r.val.1 O ω (legFirst Z s₀ mk Ω) (legSecond Z s₁ mk Ω) ∧
      r.cost ≤ L n ^ b * (1 + Z.length + (X.p₁ + 1 - X.p₀).toNat + (X.i₁ + 1 - X.i₀).toNat) := by
  obtain ⟨P, hP⟩ := legBirthGood
  obtain ⟨R, hR⟩ := birthGood
  refine ⟨(P.c + P.e + a + 1) + (R.c + R.e + 0 + 1), ?_⟩
  intro n X z₀ z₁ s₀ s₁ Ω Z mk ω rf ra rc h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 r
  obtain ⟨⟨O, o1, o2, o3, o4⟩, k1, -, -, -, -, k2⟩ := hP n _ X z₀ z₁ s₀ s₁ Ω Z mk ω rf ra rc h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨g1, g2⟩ := hR n _ _ O o4
  have u : P.unit n (L n ^ a) ≤ L n ^ (P.c + P.e + a + 1) := unit_le (a := a) P (lg_le_L n) le_rfl
  have u' : R.unit n 0 ≤ L n ^ (R.c + R.e + 0 + 1) := unit_le (a := 0) R (lg_le_L n) (Nat.zero_le _)
  have m1 := pow_mono n (show P.c + P.e + a + 1 ≤ (P.c + P.e + a + 1) + (R.c + R.e + 0 + 1) by omega)
  have m2 := pow_mono n (show R.c + R.e + 0 + 1 ≤ (P.c + P.e + a + 1) + (R.c + R.e + 0 + 1) by omega)
  refine ⟨O, o1, o2, o3, Birth.Good.mono o4 (u.trans m1), by have := g1; rw [o1, o2, o3] at this; exact this, ?_⟩
  have e : (legBirthT X z₀ z₁ rf ra rc h Ω Z).val.names = (X.i₁ + 1 - X.i₀).toNat := by unfold Birth.names; rw [k1]
  rw [e] at g2
  have c : r.cost = (legBirthT X z₀ z₁ rf ra rc h Ω Z).cost + ((birthT (legBirthT X z₀ z₁ rf ra rc h Ω Z).val).cost + 0) := rfl
  have w : (X.p₁ + 1 - X.p₀).toNat = (X.p₁ - X.p₀).toNat + 1 := by have := h1.pivots.1; omega
  rw [c, w]
  generalize L n ^ ((P.c + P.e + a + 1) + (R.c + R.e + 0 + 1)) = T at m1 m2 ⊢
  have q1 := k2.trans (Nat.mul_le_mul_right _ (u.trans m1))
  have q2 := g2.trans (Nat.mul_le_mul_right _ (u'.trans m2))
  calc _ ≤ T * (Z.length + (X.p₁ - X.p₀).toNat + 1) + T * ((X.i₁ + 1 - X.i₀).toNat + 1) := by omega
    _ = _ := by ring

/-- **lem:layer-solvers (b).**  "If the reference moves over `k ≥ 1` events, and the change of each leg of each pivot is given by `≲ k` signed intervals, the solvers are moved in `≲ (1 + N + W) k` time."  "The old solvers can still be read": `s` is an argument that stays.

`U`, `V`: the lists of signed intervals `(p, x, y, v)` of the two legs, at most `w W k` with `w ≲ 1`.  "Each change is also a sum of `k` signed patches through ordered states, one for each event": the two paths. -/
theorem lem_layer_solvers_b (a : ℕ) : ∃ b, ∀ (n m k w : ℕ) (K : Birth) (O : Origin) (s : LayerSolver) (ω α β α' β' : Mat) (rf ra ra' rc : Entry) (U V : List Shift), K.Good O m (L n ^ a) → s.Is K O ω α β →
    rf.Reads K.X.left ω (L n ^ a) → ra.Reads K.X.right α (L n ^ a) → ra'.Reads K.X.right α' (L n ^ a) → rc.Reads K.right β (L n ^ a) →
    (∀ v ∈ U ++ V, v.2.1 ≤ v.2.2.1) → (∀ v ∈ U, K.X.p₀ ≤ v.1 ∧ v.1 ≤ K.X.p₁) → (∀ x p, K.X.right.Feas x p → α' x p = α x p + nameLine U p x) → (∀ p z, K.right.Feas p z → β' p z = β p z + nameLine V p z) →
    Path K.X.right k α α' → Path K.right k β β' → 1 ≤ k → w ≤ L n ^ a → U.length + V.length ≤ w * (K.marks * k) → m + w * (K.marks * k) ≤ n →
    let r := refitT K s rf ra ra' rc U V
    r.val.1.Is K O ω α' β' ∧ r.cost ≤ L n ^ b * ((1 + K.names + K.marks) * k) := by
  obtain ⟨P, hP⟩ := refitGood
  refine ⟨(P.c + P.e + a + 1) + (a + 1), ?_⟩
  intro n m k w K O s ω α β α' β' rf ra ra' rc U V h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 r
  obtain ⟨g1, -, -, g2⟩ := hP m _ k w K O s ω α β α' β' rf ra ra' rc U V h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h15
  refine ⟨g1, g2.trans (Nat.mul_le_mul_right _ ?_)⟩
  have u : P.unit (m + w * (K.marks * k)) (L n ^ a) ≤ L n ^ (P.c + P.e + a + 1) := unit_le (a := a) P ((DynLIS.CubeBlock.K3.lg_mono h16).trans (lg_le_L n)) le_rfl
  have six := six_le n
  have one := one_le_pow n a
  have v : w + 1 ≤ L n ^ (a + 1) := by
    calc w + 1 ≤ L n ^ a * 2 := by omega
      _ ≤ L n ^ a * L n := Nat.mul_le_mul_left _ (by omega)
      _ = _ := (pow_succ _ _).symm
  rw [pow_add]
  exact Nat.mul_le_mul u v

/-- **lem:layer-solvers (c).**  "If the family changes by `e` steps, each by one on an interval of sites for a single input, the solvers are changed in `≲ 1 + e` time.  A step on all sites that the input has in the rectangle does not count."

`U`: for each input that changes its list of steps, every input once; no list is empty.  A step on all sites is a number that is stored beside `ω_i`: it is not in `U`, and the new family here is without it. -/
theorem lem_layer_solvers_c (a : ℕ) : ∃ b, ∀ (n : ℕ) (K : Birth) (O : Origin) (s : LayerSolver) (ω ω' α β : Mat) (rf rf' ra rc : Entry) (U : List (ℤ × List (Bool × ℤ × ℤ))), K.Good O n (L n ^ a) → s.Is K O ω α β →
    Rising K.X.left ω' → rf.Reads K.X.left ω (L n ^ a) → rf'.Reads K.X.left ω' (L n ^ a) → ra.Reads K.X.right α (L n ^ a) → rc.Reads K.right β (L n ^ a) →
    U.Pairwise (fun u v => u.1 ≠ v.1) → (∀ u ∈ U, u.2 ≠ []) → (∀ u ∈ U, (K.X.i₀ ≤ u.1 ∧ u.1 ≤ K.X.i₁) ∧ ∀ x, ω' u.1 x = ω u.1 x + total u.2 x) → (∀ i, (∀ u ∈ U, u.1 ≠ i) → ω' i = ω i) →
    let e := (U.map fun u => u.2.length).sum; let r := reweighT K s rf rf' ra rc U
    r.val.Is K O ω' α β ∧ r.cost ≤ L n ^ b * (1 + e) := by
  obtain ⟨P, hP⟩ := reweighGood
  refine ⟨(P.c + P.e + a + 1) + 1, ?_⟩
  intro n K O s ω ω' α β rf rf' ra rc U h1 h2 h3 h4 h5 h6 h7 h8 h8' h9 h10 e r
  obtain ⟨g1, g2⟩ := hP n _ K O s ω ω' α β rf rf' ra rc U h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  refine ⟨g1, g2.trans ?_⟩
  have u : P.unit n (L n ^ a) ≤ L n ^ (P.c + P.e + a + 1) := unit_le (a := a) P (lg_le_L n) le_rfl
  have six := six_le n
  have l : ∀ U : List (ℤ × List (Bool × ℤ × ℤ)), (∀ u ∈ U, u.2 ≠ []) → (U.map fun u => u.2.length + 1).sum ≤ 2 * (U.map fun u => u.2.length).sum := fun U => by
    induction U with
    | nil => intro _; rfl
    | cons u U ih =>
      intro h
      have := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
      have := List.length_pos_of_ne_nil (h u List.mem_cons_self)
      simp only [List.map_cons, List.sum_cons]; omega
  have := l U h8'
  rw [pow_succ]
  calc _ ≤ L n ^ (P.c + P.e + a + 1) * (2 * (1 + e)) := Nat.mul_le_mul u (by omega)
    _ ≤ L n ^ (P.c + P.e + a + 1) * (L n * (1 + e)) := by gcongr; omega
    _ = _ := by ring

end RangeLIS.Curve.Text
