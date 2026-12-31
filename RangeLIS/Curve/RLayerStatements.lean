import RangeLIS.Curve.RLayerDefs
import RangeLIS.Curve.RJointStatements
import RangeLIS.Curve.RIndexStatements
import RangeLIS.BelowHalf.StoreArr

/-!
# R5, charges on one layer: the statements

**Paper:** `lem:layer-solvers`.

| text | here |
|---|---|
| "At a leg adoption the reference moves through `c ≥ 1` real changes. Each of the two leg matrices gives, per pivot, `O(c)` interval jumps in its vertical argument" | `VA`, `VC` with `VA.length + VC.length ≤ w (r c)`, `r` the number of pivots |
| "Individual geometric changes in each leg are masks through ordered matrices, even on the extended domain" | the two hypotheses `Path`; from the dates and paper 2: `legPath` in `RLegs.lean` |
| "The total cost beyond the leg adoption itself is `≲ (1 + N + r) c`", with "Install R1 separately on these two differences for `≲ 1 + r c`" | `RefitGood`; the indices of R1 are returned and right |
| "For an update of `u` intervals this costs `≲ 1 + u` over affected names" | `ReweighGood`; each affected name counts one |
| "With (5) and R4 initialize a live maximum for each nonempty input" | `BirthGood`: `≲ 1 + N` beyond the oracles of (5) |

**Use in D4 (30).**  With `N ≤ S`, `c ≤ H`, `RefitGood` is the local part `U₁ (1 + S + r) H` of the hypothesis `hA` of `high_save`: `U₁ = P · (w + 1)`; `refit_local` says it in these letters.

**What is given, not computed.**  The lists `VA`, `VC` are inputs of `refitT`: "Such lists follow from the actual route output differences, or from the raw small leg changes".  Finding them is not in the price of `RefitGood`; who uses it pays for them.

**Differences.**  (1) `f` is constant during a leg adoption, the legs are constant when the inputs change: "At a simultaneous change, complete the geometry work on the old settled weights, then apply the exterior changes to the new reference".  (2) Every name has all pivots (full matrices), so there are no suffixes `Q_i`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf (Dual.Base Dual.Roots Dual.Is)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top)
open RangeLIS.BelowHalf.Store (Cold Vec Table)
open DynLIS.CubeOuter (Price lg)

/-- Pivots × terminals. -/
def Birth.right (K : Birth) : Shape := full K.X.p₀ K.X.p₁ K.z₀ K.z₁

/-- The initial matrices, and the initial functions of the live maxima: weights, maxima, slack, witness. -/
structure Origin where
  f : Mat
  A : Mat
  C : Mat
  b : Mat
  G : Mat
  g : Mat
  u : Mat

/-- What is given at the birth. -/
structure Birth.Good (K : Birth) (O : Origin) (n κ : ℕ) : Prop where
  slab : K.X.Good n
  pivots : K.X.p₁ - K.X.p₀ < 2 ^ K.X.d
  ends : K.z₀ ≤ K.z₁ ∧ K.z₁ - K.z₀ ≤ n
  names : Rising K.X.left O.f
  legs : Rising K.X.right O.A
  pick : K.pick.Good K.X O.f O.A κ
  axes : ∀ i, (K.base i).lo = K.X.p₀ ∧ (K.base i).hi = K.X.p₁ ∧ (K.base i).x0 = K.z₀ ∧ (K.base i).x1 = K.z₁
  base : ∀ i, K.X.i₀ ≤ i → i ≤ K.X.i₁ → (K.base i).Good κ K.right O.C (O.b i) (O.G i) (O.g i) (O.u i)
  first : ∀ i, K.X.i₀ ≤ i → i ≤ K.X.i₁ → Top K.X.right (O.f i) O.A (O.b i)

/-- **The version `s` is right** for the weights `f` and the legs `A`, `C`. -/
structure LayerSolver.Is (K : Birth) (O : Origin) (s : LayerSolver) (f A C : Mat) : Prop where
  names : Rising K.X.left f
  legs : Rising K.X.right A
  joint : s.J.Is K.pick K.X O.f O.A f A K.X.x₀ K.X.x₁
  live : ∃ F, Table.Is K.X.i₀ K.X.i₁ s.L F ∧ ∀ i, K.X.i₀ ≤ i → i ≤ K.X.i₁ → ∃ R W G, F i = some R ∧ Top K.X.right (f i) A W ∧ Dual.Is (K.base i) K.right (O.b i) (O.G i) (O.g i) (O.u i) R C W G

/-- The numbers of names and of pivots. -/
def Birth.names (K : Birth) : ℕ := (K.X.i₁ + 1 - K.X.i₀).toNat
def Birth.marks (K : Birth) : ℕ := (K.X.p₁ + 1 - K.X.p₀).toNat

/-- The start. -/
def BirthGood (P : Price) : Prop := ∀ (n κ : ℕ) (K : Birth) (O : Origin), K.Good O n κ → (birthT K).val.Is K O O.f O.A O.C ∧ (birthT K).cost ≤ P.unit n 0 * (K.names + 1)

/-- **R5, a leg adoption.** -/
def RefitGood (P : Price) : Prop := ∀ (n κ c w : ℕ) (K : Birth) (O : Origin) (s : LayerSolver) (f A C A' C' : Mat) (rf ra ra' rc : Entry) (VA VC : List Shift), K.Good O n κ → s.Is K O f A C →
  rf.Reads K.X.left f κ → ra.Reads K.X.right A κ → ra'.Reads K.X.right A' κ → rc.Reads K.right C κ →
  (∀ v ∈ VA ++ VC, v.2.1 ≤ v.2.2.1) → (∀ v ∈ VA, K.X.p₀ ≤ v.1 ∧ v.1 ≤ K.X.p₁) → (∀ x p, K.X.right.Feas x p → A' x p = A x p + nameLine VA p x) → (∀ p j, K.right.Feas p j → C' p j = C p j + nameLine VC p j) →
  Path K.X.right c A A' → Path K.right c C C' → 1 ≤ c → VA.length + VC.length ≤ w * (K.marks * c) → let r := refitT K s rf ra ra' rc VA VC
    r.val.1.Is K O f A' C' ∧ Exact r.val.2.1.testT K.X.right (fun x p => A' x p - A x p) (P.unit (n + w * (K.marks * c)) κ) ∧
      Exact r.val.2.2.testT K.right (fun p j => C' p j - C p j) (P.unit (n + w * (K.marks * c)) κ) ∧
      r.cost ≤ P.unit (n + w * (K.marks * c)) κ * (w + 1) * ((1 + K.names + K.marks) * c)

/-- **R5, a new input family.** -/
def ReweighGood (P : Price) : Prop := ∀ (n κ : ℕ) (K : Birth) (O : Origin) (s : LayerSolver) (f f' A C : Mat) (rf rf' ra rc : Entry) (U : List (ℤ × List (Bool × ℤ × ℤ))), K.Good O n κ → s.Is K O f A C →
  Rising K.X.left f' → rf.Reads K.X.left f κ → rf'.Reads K.X.left f' κ → ra.Reads K.X.right A κ → rc.Reads K.right C κ →
  U.Pairwise (fun u v => u.1 ≠ v.1) → (∀ u ∈ U, (K.X.i₀ ≤ u.1 ∧ u.1 ≤ K.X.i₁) ∧ ∀ x, f' u.1 x = f u.1 x + total u.2 x) → (∀ i, (∀ u ∈ U, u.1 ≠ i) → f' i = f i) → let r := reweighT K s rf rf' ra rc U
    r.val.Is K O f' A C ∧ r.cost ≤ P.unit n κ * ((U.map fun u => u.2.length + 1).sum + 1)

/-- **The local part of (30)**, in the letters of D4: at most `S` names, `r` pivots, at most `H` events. -/
theorem refit_local {P : Price} (h : RefitGood P) {n κ c w S r H : ℕ} {K : Birth} {O : Origin} {s : LayerSolver} {f A C A' C' : Mat} {rf ra ra' rc : Entry} {VA VC : List Shift} (hK : K.Good O n κ)
    (hs : s.Is K O f A C) (h1 : rf.Reads K.X.left f κ) (h2 : ra.Reads K.X.right A κ) (h3 : ra'.Reads K.X.right A' κ) (h4 : rc.Reads K.right C κ) (h5 : ∀ v ∈ VA ++ VC, v.2.1 ≤ v.2.2.1) (h5' : ∀ v ∈ VA, K.X.p₀ ≤ v.1 ∧ v.1 ≤ K.X.p₁)
    (h6 : ∀ x p, K.X.right.Feas x p → A' x p = A x p + nameLine VA p x) (h7 : ∀ p j, K.right.Feas p j → C' p j = C p j + nameLine VC p j) (h8 : Path K.X.right c A A') (h9 : Path K.right c C C')
    (h10 : 1 ≤ c) (h11 : VA.length + VC.length ≤ w * (K.marks * c)) (hS : K.names ≤ S) (hr : K.marks = r) (hH : c ≤ H) :
    (refitT K s rf ra ra' rc VA VC).cost ≤ P.unit (n + w * (r * c)) κ * (w + 1) * ((1 + S + r) * H) := by
  subst hr
  exact (h n κ c w K O s f A C A' C' rf ra ra' rc VA VC hK hs h1 h2 h3 h4 h5 h5' h6 h7 h8 h9 h10 h11).2.2.2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hH))

end RangeLIS.Curve
