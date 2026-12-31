import RangeLIS.PaperText.FHistoryMain

/-!
# Letter D: cells, layers and the random sample (B2 and B3): definitions only

**Paper:** `lem:cells`, `lem:terms`, `lem:dense`.

Points, chains, `ch`, transfers `tr`, spans, ranks, events, dates and `Hits` are those of paper 2 in Lean (`PaperText/FDefs.lean`, `FHistory.lean`); paper 2 has the same argument with 256 bins and a quarter of the layers.

| words of the text | here |
|---|---|
| `L = ⌈log₂(64(n+2))⌉`, `M = 256 L⁶`, `δ = 1/M`, `η = L⁻³`, `Q = 16(3B₀+20)L⁵` | `bits n` (paper 2), `bins n`, `draws B n`; `lost B n` is the integer `ηQ = 16(3B₀+20)L²` |
| "the divider `μ = ⌊(α+β+1)/2⌋`", children `[α, μ-1]`, `[μ, β]` | `mid α β` (paper 2); `nodes`: all nodes with a crossing |
| "`M` bins of equal width for `[0,V)` and for each `[2^h V, 2^{h+1} V)`" | `bin M V v`, the number of the bin of the value `v`; `bin < M` means `v < V`. No rounding of `V/M` |
| "partition starts and terminals by `T₀(x,μ)`, `T₀(μ,j)`" | `Node.starts i`, `Node.ends k` |
| "all pairs with both values below `V` in a single low rectangle … The other nonempty products are high rectangles" | `Node.Low x j`; `Node.highs`, the pairs `(i,k)` of bins |
| "`X_C = [x₁,x₂]`, `Z_C = [z₁,z₂]`" | `Node.rect (i,k)` |
| "all points of rank `1 + (χ mod Λ)`, or an empty layer if more than `M m_C/Λ` points have that rank" | `drawn M P₀ a b x₁ z₂ χ` |
| "A contact" of a pair in a layer: a pivot `p` with `x ≤ p₂ ≤ j`, "equality in the two-leg offer" | `Below.Hits P a b L x j`. The pivot is a vertex: its point may have disappeared from `P` |
| "a fraction at least `1-η` of its layers" | `L³ · missing < Q` |
| "every date of the true history, including initial, closing and intermediate file states", "two dates, slab, span and feasible pair", "both global orientations" | `Use` (which cell, when), `Use.Ok`, `AllDense` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Sample

open Finset RangeLIS.PaperText.Below

/-! ### The constants -/

/-- `M = 256 L⁶`. -/
def bins (n : ℕ) : ℕ := 256 * bits n ^ 6
/-- `Q = 16 (3B₀+20) L⁵`. -/
def draws (B n : ℕ) : ℕ := 16 * (3 * B + 20) * bits n ^ 5
/-- `ηQ = 16 (3B₀+20) L²`. -/
def lost (B n : ℕ) : ℕ := 16 * (3 * B + 20) * bits n ^ 2

/-! ### Cells -/

/-- The number of the bin of a value: `0 … M-1` for `[0,V)`, and `M(h+1) … M(h+2)-1` for `[2^h V, 2^{h+1} V)`. -/
def bin (M V v : ℕ) : ℕ :=
  if v < V then v * M / V else M * (Nat.log 2 (v / V) + 1) + (v - 2 ^ Nat.log 2 (v / V) * V) * M / (2 ^ Nat.log 2 (v / V) * V)

/-- One internal node: labels `[α,β]`, slab `(a,b]`, points at birth, number of bins, threshold. -/
structure Node where
  (α β : ℤ)
  (P₀ : Finset Pt)
  (a b : ℤ)
  (M V : ℕ)

/-- Starts `x₁ … x₂` and terminals `z₁ … z₂`. -/
structure Rect where
  (x₁ x₂ z₁ z₂ : ℤ)

/-- The pair `(x,j)` is in the rectangle. -/
def Rect.Has (R : Rect) (x j : ℤ) : Prop := (R.x₁ ≤ x ∧ x ≤ R.x₂) ∧ R.z₁ ≤ j ∧ j ≤ R.z₂

namespace Node

variable (N : Node)

/-- `T₀(x,j)`, the transfer of the slab at birth. -/
def T (x j : ℤ) : ℕ := tr N.P₀ N.a N.b x j
/-- "Only the pairs `x < μ ≤ j` belong to its crossing." -/
def Crosses (x j : ℤ) : Prop := (N.α ≤ x ∧ x < mid N.α N.β) ∧ mid N.α N.β ≤ j ∧ j ≤ N.β
/-- "both values below `V`" -/
def Low (x j : ℤ) : Prop := N.T x (mid N.α N.β) < N.V ∧ N.T (mid N.α N.β) j < N.V
/-- The starts with `T₀(x,μ)` in bin `i`. -/
def starts (i : ℕ) : Finset ℤ := (Ico N.α (mid N.α N.β)).filter fun x => bin N.M N.V (N.T x (mid N.α N.β)) = i
/-- The terminals with `T₀(μ,j)` in bin `k`. -/
def ends (k : ℕ) : Finset ℤ := (Icc (mid N.α N.β) N.β).filter fun j => bin N.M N.V (N.T (mid N.α N.β) j) = k
/-- **The high cells**: the pairs of bins that occur, without those with both values below `V`. -/
def highs : Finset (ℕ × ℕ) :=
  ((Ico N.α (mid N.α N.β) ×ˢ Icc (mid N.α N.β) N.β).filter fun p => ¬ (N.T p.1 (mid N.α N.β) < N.V ∧ N.T (mid N.α N.β) p.2 < N.V)).image
    fun p => (bin N.M N.V (N.T p.1 (mid N.α N.β)), bin N.M N.V (N.T (mid N.α N.β) p.2))
/-- `X_C × Z_C`. -/
def rect (κ : ℕ × ℕ) : Rect := ⟨lo (N.starts κ.1), hi (N.starts κ.1), lo (N.ends κ.2), hi (N.ends κ.2)⟩
/-- `Λ = T₀(x₁,z₂)`. -/
def len (κ : ℕ × ℕ) : ℕ := N.T (N.rect κ).x₁ (N.rect κ).z₂
/-- `m_C`: the number of points of the span `(x₁,z₂]`, at birth. -/
def mass (κ : ℕ × ℕ) : ℕ := (span N.P₀ N.a N.b (N.rect κ).x₁ (N.rect κ).z₂).card

end Node

/-- All nodes with a crossing in the dyadic tree over the labels `[α,β]`, to depth `k`.  A tree that stops earlier has some of them. -/
def nodes : ℕ → ℤ → ℤ → List (ℤ × ℤ)
  | 0, _, _ => []
  | k + 1, α, β => if α < β then (α, β) :: (nodes k α (mid α β - 1) ++ nodes k (mid α β) β) else []

/-! ### Layers -/

/-- The points of the span that have rank `ρ` at birth; none if there are more than `M m_C / Λ`. -/
def layerAt (M : ℕ) (P₀ : Finset Pt) (a b x₁ z₂ : ℤ) (ρ : ℕ) : Finset Pt :=
  let A := (span P₀ a b x₁ z₂).filter fun p => rank P₀ a b x₁ z₂ p = ρ
  if A.card * tr P₀ a b x₁ z₂ ≤ M * (span P₀ a b x₁ z₂).card then A else ∅

/-- **The layer of the random integer `χ`**: rank `1 + (χ mod Λ)`. -/
def drawn (M : ℕ) (P₀ : Finset Pt) (a b x₁ z₂ : ℤ) (χ : ℕ) : Finset Pt :=
  layerAt M P₀ a b x₁ z₂ (1 + χ % tr P₀ a b x₁ z₂)

/-- How many of the `Q` layers ("keep duplicates and count empty layers") have no contact for the pair `(x,j)`, at the date with the points `P`. -/
def missing {Q : ℕ} (M : ℕ) (χ : Fin Q → ℕ) (P₀ P : Finset Pt) (a b x₁ z₂ x j : ℤ) : ℕ :=
  (univ.filter fun q => ¬ Hits P a b (drawn M P₀ a b x₁ z₂ (χ q)) x j).card

/-! ### Every date, every slab, every span, both orientations -/

/-- A cell in use: `g` says whether we are in the turned grid, the birth is the date `d₀`, the present is `d`, the slab is `(a,b]`, the span has the heights `(x₁,z₂]`. A date is a number of events. -/
structure Use where
  g : Bool
  (d₀ d : ℕ)
  (a b x₁ z₂ : ℤ)

/-- `Λ`, at birth. -/
def Use.len (X n : ℕ) (P : Finset Pt) (es : List Ev) (u : Use) : ℕ := tr (ptsAt X n P es u.g u.d₀) u.a u.b u.x₁ u.z₂

/-- The conditions: dates in order, slab and span in the grid, and "no cell lasts longer than `δΛ` physical events on its span". -/
structure Use.Ok (M X n : ℕ) (P : Finset Pt) (es : List Ev) (u : Use) : Prop where
  dates : u.d₀ ≤ u.d ∧ u.d ≤ es.length
  slab : 0 ≤ u.a ∧ u.a ≤ u.b ∧ u.b ≤ X
  span : 0 ≤ u.x₁ ∧ u.z₂ ≤ n
  pos : 1 ≤ u.len X n P es
  life : M * ((evsAt X n es u.g u.d₀ u.d).filter fun e => decide (e.InBox u.a u.b u.x₁ u.z₂)).length ≤ u.len X n P es

/-- **Simultaneous density**: for all cells in use, at the date of the use, every feasible pair in the span with (22) has a contact in more than a fraction `1 - 1/L³` of the layers.
The sentence quantifies over all cells, so it holds also for a cell that is chosen by means of the draws `χ`. -/
def AllDense {Q : ℕ} (M L X n : ℕ) (P : Finset Pt) (es : List Ev) (χ : Fin Q → ℕ) : Prop :=
  ∀ u : Use, u.Ok M X n P es → ∀ x j, u.x₁ ≤ x → x ≤ j → j ≤ u.z₂ →
    M * u.len X n P es ≤ M * tr (ptsAt X n P es u.g u.d₀) u.a u.b x j + 2 * u.len X n P es →
    L ^ 3 * missing M χ (ptsAt X n P es u.g u.d₀) (ptsAt X n P es u.g u.d) u.a u.b u.x₁ u.z₂ x j < Q

/-! ### The run against an adversary that sees only the answers -/

variable {Op Ans : Type}

/-- State and events after a list of operations. -/
def _root_.RangeLIS.PaperText.Below.World.play (W : World Op Ans) (ops : List Op) : W.F × List Ev :=
  ops.foldl (fun s o => (W.next s.1 o, s.2 ++ W.evs s.1 o)) (W.init, [])

/-- **The run**: operations and answers after `s` steps, if the program answers `alg χ ops o` to the operation `o` after the operations `ops`, with the random integers `χ`.  The adversary `adv` gets the list of the answers. -/
def runOf {Ω : Type} (alg : Ω → List Op → Op → Ans) (adv : List Ans → Op) (χ : Ω) : ℕ → List Op × List Ans
  | 0 => ([], [])
  | s + 1 => ((runOf alg adv χ s).1 ++ [adv (runOf alg adv χ s).2], (runOf alg adv χ s).2 ++ [alg χ (runOf alg adv χ s).1 (adv (runOf alg adv χ s).2)])

/-- The operations of the true history, in which every answer is right.  No random number occurs here. -/
def trueOps (W : World Op Ans) (adv : List Ans → Op) : ℕ → List Op
  | 0 => []
  | s + 1 => trueOps W adv s ++ [adv (W.hist adv s).2]

end RangeLIS.Curve.Sample
