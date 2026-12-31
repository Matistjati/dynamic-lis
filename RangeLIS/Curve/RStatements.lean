import RangeLIS.Curve.RSwapDefs

/-!
# R3 and R4: the statements (contracts; the theorems are `manyPointsGood`, `runsGood`, `manyRunsGood`, `swapGood`)

**Paper:** `lem:new-maxima`, `lem:renew`.

Finite integer matrices with increasing differences; no grid, no chains.  Every statement is a contract `… (P : Price) : Prop` about one program, with the fixed price `P.unit n κ = c · lg n ^ e · (κ + 1)`: `n` bounds the lengths of both axes, `κ` one reading of the matrix or of the old optimizer and the factor of the screen.

| text | here |
|---|---|
| R3, "`m` specified new maxima and their two extreme winners cost `≲ 1 + m + k`", with additive price `P` | `PointsGood`: price `· (m + k + φ + ρ + 1)` |
| R3, "the entire run list of `G' - G` also costs `≲ 1 + k`"; "the total internal variation is at most `2k`" | `RunsGood`: at most `2 k + 1` runs, price `· (k + φ + ρ + 1)` |
| R3, "**Ordered boxes.** Allow `a` subproblems on ordered boxes of one difference `D`. Each has its own site weights and old solver. … the total bound is `≲ 1 + a + m + k + P`"; "the sum of internal variations over boxes is at most `4 k`" | `ManyPointsGood`, `ManyRunsGood`: `φ` and `ρ` are paid once for the whole list |
| R4, "a live maximum on `M, b` can be replaced by one on `M', b'` for cost `≲ 1 + k`. This gives all runs of `G' - G`. Persistent versions remain readable" | `SwapGood` |
| R4, "On changed rows there are `O(k)` distinct new witness values" | `new_witnesses` (`RWitness.lean`): at most `8 (k + h)` |
| R4, "`G(j) = max_p (h(p) + M(p, j))`", the second old live maximum | `second_view` (`RView.lean`) |

**What is given** (`Screen`, `Solver`, `m`): programs with a price.  **What is not given**: the masks and the matrices in between; `Path` and `Masks` are hypotheses only, and no program has them as an argument.  The number of rows and of columns enters through `lg n` alone.

**Differences.**  (1) The text writes `k` for the steps of the matrix and for those of the weights; here these are `k` and `ws.length`.  (2) "Sort the arguments": here the requested columns come in order.  (3) The new matrix is never read by `swapT`, only the screen and the ordered points of `M' - M` are used; a reader of `M'` is
needed to read the new version.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins Sits SitEnds Up clamp)
open RangeLIS.BelowHalf (Dual.Base Dual.Roots Dual.Is Dual.ReadsMat Dual.sign)
open DynLIS.CubeOuter (Price lg)

/-! ### The words -/

/-- The rectangle of the axes. -/
def Axes.shape (X : Axes) : Shape := full X.r₀ X.r₁ X.c₀ X.c₁

/-- "The same nonempty axes"; `n` bounds their lengths, and `d` is a number of halvings that is enough for both. -/
structure Axes.Good (X : Axes) (n : ℕ) : Prop where
  rows : X.r₀ ≤ X.r₁ ∧ X.r₁ - X.r₀ ≤ n ∧ X.r₁ - X.r₀ < 2 ^ X.d
  cols : X.c₀ ≤ X.c₁ ∧ X.c₁ - X.c₀ ≤ n ∧ X.c₁ - X.c₀ < 2 ^ X.d
  depth : X.d ≤ lg n + 1

/-- `q` is the greatest (`top`) or the least element of `A`. -/
def Extreme (top : Bool) (A : Set ℤ) (q : ℤ) : Prop := if top then IsGreatest A q else IsLeast A q

/-- **"The old persistent optimizer allows unrestricted reads with both extremes and unit interval weight shifts, at cost `≲ 1`."**  `I s w`: the version `s` belongs to the weights `w`, for the one matrix `M`.  A shift gives a new version; `s` stays as it is. -/
structure Solver.Good {σ : Type} (O : Solver σ) (S : Shape) (M : Mat) (κ : ℕ) (I : σ → (ℤ → ℤ) → Prop) : Prop where
  ask : ∀ s w G, I s w → Top S w M G → ∀ j, S.Col j → let r := O.ask s j
    r.val.1 = G j ∧ IsLeast {p | Wins S w M G p j} r.val.2.1 ∧ IsGreatest {p | Wins S w M G p j} r.val.2.2 ∧ r.cost ≤ κ
  shift : ∀ s w, I s w → ∀ up v v', let r := O.shift s up v v'
    I r.val (fun p => if v ≤ p ∧ p ≤ v' then w p + Dual.sign up else w p) ∧ r.cost ≤ κ

/-- "Put `D(p, j) = b'(p) - b(p) + M'(p, j) - M(p, j)`." -/
def change (b b' : ℤ → ℤ) (M M' : Mat) : Mat := fun p j => b' p - b p + (M' p j - M p j)

/-- The weighted entries `b(p) + M(p, j)`. -/
def weighted (b : ℤ → ℤ) (M : Mat) : Mat := fun p j => b p + M p j

/-! ### R3 -/

/-- **R3, given columns.**  For every requested column the new maximum and its least (`top = false`) or greatest (`top = true`) new winner. -/
def PointsGood (P : Price) : Prop := ∀ (σ : Type) (n κ φ ρ k : ℕ) (X : Axes) (O : Solver σ) (Q : Screen) (I : σ → (ℤ → ℤ) → Prop) (M M' : Mat)
  (b b' G' : ℤ → ℤ) (s : σ) (xs : List ℤ), X.Good n → O.Good X.shape M κ I → I s b → Rising X.shape M → Rising X.shape M' → Top X.shape b' M' G' →
  Q.Good X.shape (change b b' M M') κ φ ρ → Masks X.shape k (change b b' M M') → (∀ j ∈ xs, X.shape.Col j) → xs.Pairwise (· ≤ ·) →
  ∀ top,
  let r := pointsT O Q X s top xs
  List.Forall₂ (fun j a => a.1 = G' j ∧ Extreme top {p | Wins X.shape b' M' G' p j} a.2) xs r.val ∧
    r.cost ≤ P.unit n κ * (xs.length + k + φ + ρ + 1)

/-- **R3, all runs of the change of the maximum**, "if the changes admit a sequence through matrices of increasing differences, each step being a signed mask in the weighted entries". -/
def RunsGood (P : Price) : Prop := ∀ (σ : Type) (n κ φ ρ k : ℕ) (X : Axes) (O : Solver σ) (Q : Screen) (I : σ → (ℤ → ℤ) → Prop) (M M' : Mat)
  (b b' G G' : ℤ → ℤ) (s : σ), X.Good n → O.Good X.shape M κ I → I s b → Top X.shape b M G → Top X.shape b' M' G' →
  Q.Good X.shape (change b b' M M') κ φ ρ → Path X.shape k (weighted b M) (weighted b' M') →
  let r := runsT O Q X s
  Runs (fun j => G' j - G j) X.c₀ X.c₁ r.val ∧ r.val.length ≤ 2 * k + 1 ∧ r.cost ≤ P.unit n κ * (k + φ + ρ + 1)

/-! ### R3 on ordered boxes -/

/-- The rectangle of a subproblem. -/
def Job.shape {σ : Type} (J : Job σ) : Shape := full J.r₀ J.r₁ J.c₀ J.c₁

/-- The box of `J` comes before the box of `J'`: "each last corner at most the next first corner". -/
def Job.Before {σ : Type} (J J' : Job σ) : Prop := J.r₁ ≤ J'.r₀ ∧ J.c₁ ≤ J'.c₀

/-- What is known of a subproblem: its box is not empty and lies in the matrix, `2 ^ d` is more than the length of its axes, and its version belongs to the weights `b` and the old matrix `M` on its box. -/
structure Job.Good {σ : Type} (J : Job σ) (S : Shape) (M : Mat) (κ d : ℕ) (b : ℤ → ℤ) : Prop where
  box : (⟨J.r₀, J.r₁, J.c₀, J.c₁⟩ : Box).In S
  small : J.r₁ - J.r₀ < 2 ^ d ∧ J.c₁ - J.c₀ < 2 ^ d
  old : ∃ I, J.O.Good J.shape M κ I ∧ I J.s b

/-- **R3 on ordered boxes, given columns.**  Every subproblem `x.1` has its own weights `b x.1`, its own old optimizer and its own list `x.2` of columns; the matrices `M`, `M'` and the screen of `M' - M` are common to all.  (A common change `w` of the weights is a change of the matrix: take `M' p j + w p` for `M' p j`.) -/
def ManyPointsGood (P : Price) : Prop := ∀ (σ : Type) (n κ φ ρ k d : ℕ) (S : Shape) (M M' : Mat) (Q : Screen) (b G' : Job σ → ℤ → ℤ) (js : List (Job σ × List ℤ)),
  d ≤ lg n + 1 → Rising S M → Rising S M' → Q.Good S (fun p j => M' p j - M p j) κ φ ρ → Masks S k (fun p j => M' p j - M p j) →
  js.Pairwise (fun x y => x.1.Before y.1) → (∀ x ∈ js, x.1.Good S M κ d (b x.1) ∧ Top x.1.shape (b x.1) M' (G' x.1) ∧ (∀ j ∈ x.2, x.1.shape.Col j) ∧ x.2.Pairwise (· ≤ ·)) →
  ∀ top,
  let r := manyPointsT Q d top js
  List.Forall₂ (fun x A => List.Forall₂ (fun j a => a.1 = G' x.1 j ∧ Extreme top {p | Wins x.1.shape (b x.1) M' (G' x.1) p j} a.2) x.2 A) js r.val ∧
    r.cost ≤ P.unit n κ * (js.length + (js.map fun x => x.2.length).sum + k + φ + ρ + 1)

/-- **R3 on ordered boxes, all runs of the changes of the maxima**, at most `4 k` more than there are boxes. -/
def ManyRunsGood (P : Price) : Prop := ∀ (σ : Type) (n κ φ ρ k d : ℕ) (S : Shape) (M M' : Mat) (Q : Screen) (b G G' : Job σ → ℤ → ℤ) (js : List (Job σ)),
  d ≤ lg n + 1 → Q.Good S (fun p j => M' p j - M p j) κ φ ρ → Path S k M M' → js.Pairwise (fun J J' => J.Before J' ∧ J.id ≠ J'.id) →
  (∀ J ∈ js, J.Good S M κ d (b J) ∧ Top J.shape (b J) M (G J) ∧ Top J.shape (b J) M' (G' J)) →
  let r := manyRunsT Q d js
  List.Forall₂ (fun J R => Runs (fun j => G' J j - G J j) J.c₀ J.c₁ R) js r.val ∧ (r.val.map List.length).sum ≤ js.length + 4 * k ∧
    r.cost ≤ P.unit n κ * (js.length + k + φ + ρ + 1)

/-! ### R4 -/

/-- **R4.**  `B` are the axes and the initial functions of the live maximum, `R` any version of it, for the matrix `M` and the weights `b`.  In one step it becomes the version for `M'` and `b' = b + ` the sum of `ws`: weights, maxima, slack and a nondecreasing witness are right (`Dual.Is`).  The version `R` is an argument that stays as it is. -/
def SwapGood (P : Price) : Prop := ∀ (n κ φ ρ k : ℕ) (B : Dual.Base) (M₀ : Mat) (b₀ G₀ g₀ u₀ : ℤ → ℤ), let S := full B.lo B.hi B.x0 B.x1
  B.Good κ S M₀ b₀ G₀ g₀ u₀ → B.hi - B.lo ≤ n → B.x1 - B.x0 ≤ n →
  ∀ (R : Dual.Roots) (M M' : Mat) (b G : ℤ → ℤ) (m : ℤ → ℤ → Steps ℤ) (Q : Screen) (ws : List (Bool × ℤ × ℤ)),
    Dual.Is B S b₀ G₀ g₀ u₀ R M b G → Dual.ReadsMat m κ S M → Path S k M M' → Q.Good S (fun p j => M' p j - M p j) κ φ ρ →
    let r := swapT B m Q R ws
    ∃ G', Dual.Is B S b₀ G₀ g₀ u₀ r.val.1 M' (fun p => b p + total ws p) G' ∧ Runs (fun j => G' j - G j) B.x0 B.x1 r.val.2 ∧
      r.val.2.length ≤ 2 * (k + ws.length) + 1 ∧ r.cost ≤ P.unit n κ * (k + ws.length + φ + ρ + 1)

/-- **R4 with the reads of the new version**: "`G(x) = max_p b(p) + M(p, x)`, kept with its least and greatest maximisers".  If `m'` reads the new matrix, the new version answers at every column with the new maximum, its least and its greatest winner, at one price. -/
def SwapReads (P : Price) : Prop := ∀ (n κ φ ρ k : ℕ) (B : Dual.Base) (M₀ : Mat) (b₀ G₀ g₀ u₀ : ℤ → ℤ), let S := full B.lo B.hi B.x0 B.x1
  B.Good κ S M₀ b₀ G₀ g₀ u₀ → B.hi - B.lo ≤ n → B.x1 - B.x0 ≤ n →
  ∀ (R : Dual.Roots) (M M' : Mat) (b G : ℤ → ℤ) (m m' : ℤ → ℤ → Steps ℤ) (Q : Screen) (ws : List (Bool × ℤ × ℤ)),
    Dual.Is B S b₀ G₀ g₀ u₀ R M b G → Dual.ReadsMat m κ S M → Dual.ReadsMat m' κ S M' → Path S k M M' →
    Q.Good S (fun p j => M' p j - M p j) κ φ ρ →
    ∃ G', Top S (fun p => b p + total ws p) M' G' ∧ ∀ j, S.Col j → let a := BelowHalf.Dual.ask B m' (swapT B m Q R ws).val.1 j
      a.val.1 = G' j ∧ IsLeast {p | Wins S (fun p => b p + total ws p) M' G' p j} a.val.2.1 ∧
        IsGreatest {p | Wins S (fun p => b p + total ws p) M' G' p j} a.val.2.2 ∧ a.cost ≤ P.unit n κ

end RangeLIS.Curve
