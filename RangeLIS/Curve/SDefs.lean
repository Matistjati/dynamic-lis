import RangeLIS.Curve.Basic

/-!
# S1–S3, comparing optimal paths at two dates: the words (definitions only)

**Paper:** `lem:path-order`, `lem:exchange`, `thm:two-dates`.

Source: S1–S3.

| words of the text | here |
|---|---|
| "fixed feasibility with the crossed feasibility property of paper 2" | `Crossed F`: two crossed feasible pairs give the whole rectangle between them. "Full or one ordered inequality between its two indices, possibly with nondecreasing maps to heights. Either direction": `crossed_ways` (`SPath.lean`) |
| "has increasing differences there" | `Rises F M`, the library's `Rising` for any domain |
| "Two dates 0, 1 use the same cuts and factor domains" | `Factor`: one domain `F`, two matrices `M false` (date 0), `M true` (date 1) |
| "an ordered product of finitely many matrices" | factors `f 0 … f (n-1)`; factor `k` leads from cut `k` to cut `k+1` |
| "the maximum sum over feasible intermediate indices" | `Walk`, `walkSum`, `Value f n D` |
| "At each date choose the lexicographically least list of internal indices from the right" | `LastLeast`; "a componentwise least optimum": `Canon`; both are the same (`canon_iff`) |
| "the entrance and exit intervals between the diagonal paths at date d" `I_d`, `J_d` | `shade p q k d : Box`, rows `I_d`, columns `J_d` |
| "constant on feasible pairs" | `FlatOn F D b` |
| "a listed high cell `X × Z`", "fixed layers with physical leg scores `A_d`, `C_d`", "coverage of every pair at each date on a fraction at least `1-η`, `η ≤ 1/100`" | `Cell`, `Layer`, `Cell.Good` |
| "the raw first contact on at least `19/20` of the layers. A missing contact includes a layer that did not attain" | `Contacts` |
| the tests (6), the four lines (7), the ordinary test | `Test`: `plain`, `same`, `edge` |

A box here has all four corners in the text's sense only if they are feasible: the text asks for "two feasible diagonal corners", and everything is said about the feasible pairs of a box.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Mat)

/-! ### Factors -/

/-- **Crossed feasibility.**  If `a ≤ b`, `c ≤ d` and the crossed pairs `(a, d)`, `(b, c)` are feasible, then every pair of `[a, b] × [c, d]` is. -/
def Crossed (F : ℤ → ℤ → Prop) : Prop := ∀ a b c d, a ≤ b → c ≤ d → F a d → F b c → ∀ x j, a ≤ x → x ≤ b → c ≤ j → j ≤ d → F x j

/-- **Increasing differences** where the crossed pairs are feasible. -/
def Rises (F : ℤ → ℤ → Prop) (M : Mat) : Prop := ∀ a b c d, a ≤ b → c ≤ d → F a d → F b c → M a d + M b c ≤ M a c + M b d

/-- One factor of a product at the two dates `false` (0) and `true` (1). -/
structure Factor where
  F : ℤ → ℤ → Prop
  M : Bool → Mat

/-- "Each has fixed feasibility with the crossed feasibility property of paper 2 and has increasing differences there", on finite integer axes. -/
structure Factor.Good (f : Factor) : Prop where
  crossed : Crossed f.F
  rises : ∀ d, Rises f.F (f.M d)
  bounded : ∃ B, ∀ x j, f.F x j → |x| ≤ B ∧ |j| ≤ B

/-- The difference of the factor between the dates. -/
def Factor.gain (f : Factor) : Mat := fun x j => f.M true x j - f.M false x j

/-! ### Paths through a product -/

/-- `P 0 = i, P 1, …, P n = j` is a feasible list of indices at the cuts `0 … n` of the product `f 0 … f (n-1)`.  The values of `P` after `n` have no meaning. -/
def Walk (f : ℕ → Factor) (n : ℕ) (i j : ℤ) (P : ℕ → ℤ) : Prop := (P 0 = i ∧ P n = j) ∧ ∀ k < n, (f k).F (P k) (P (k + 1))

/-- The score of a path at the date `d`. -/
def walkSum (f : ℕ → Factor) (n : ℕ) (d : Bool) (P : ℕ → ℤ) : ℤ := ∑ k ∈ Finset.range n, (f k).M d (P k) (P (k + 1))

/-- The pair `(i, j)` is feasible for the product. -/
def Joined (f : ℕ → Factor) (n : ℕ) (i j : ℤ) : Prop := ∃ P, Walk f n i j P

/-- **`D d` is the product at the date `d`**: "the maximum sum over feasible intermediate indices". -/
def Value (f : ℕ → Factor) (n : ℕ) (D : Bool → Mat) : Prop := ∀ d i j, Joined f n i j → IsGreatest {s | ∃ P, Walk f n i j P ∧ walkSum f n d P = s} (D d i j)

/-- `P` is an optimal path from `i` to `j` at the date `d`. -/
def Optimal (f : ℕ → Factor) (n : ℕ) (d : Bool) (i j : ℤ) (P : ℕ → ℤ) : Prop := Walk f n i j P ∧ ∀ Q, Walk f n i j Q → walkSum f n d Q ≤ walkSum f n d P

/-- **The chosen path**: "a componentwise least optimum". -/
def Canon (f : ℕ → Factor) (n : ℕ) (d : Bool) (i j : ℤ) (P : ℕ → ℤ) : Prop := Optimal f n d i j P ∧ ∀ Q, Optimal f n d i j Q → ∀ k ≤ n, P k ≤ Q k

/-- "The lexicographically least list of internal indices **from the right**, that is, backtrack by least predecessors": at the last cut where another optimal path differs, it is greater. -/
def LastLeast (f : ℕ → Factor) (n : ℕ) (d : Bool) (i j : ℤ) (P : ℕ → ℤ) : Prop :=
  Optimal f n d i j P ∧ ∀ Q, Optimal f n d i j Q → ∀ k ≤ n, (∀ l, k < l → l ≤ n → Q l = P l) → P k ≤ Q k

/-- **The projected box of factor `k` at the date `d`**: rows `I_d = [p d k, q d k]`, columns `J_d = [p d (k+1), q d (k+1)]`, for the paths `p d` of the lower and `q d` of the upper diagonal corner. -/
def shade (p q : Bool → ℕ → ℤ) (k : ℕ) (d : Bool) : Box := ⟨p d k, q d k, p d (k + 1), q d (k + 1)⟩

/-! ### The tests -/

/-- `D` has one value on the feasible pairs of the box. -/
def FlatOn (F : ℤ → ℤ → Prop) (D : Mat) (b : Box) : Prop := ∃ c, ∀ x j, b.Has x j → F x j → D x j = c

/-- One layer of a high cell: pivots, numbered in the order of their heights, and the two legs with their domains at the two dates.  The pivots are the same at both dates. -/
structure Layer where
  FA : ℤ → ℤ → Prop
  FC : ℤ → ℤ → Prop
  A : Bool → Mat
  C : Bool → Mat

/-- The first leg as a factor. -/
def Layer.first (l : Layer) : Factor := ⟨l.FA, l.A⟩

/-- The second leg as a factor. -/
def Layer.last (l : Layer) : Factor := ⟨l.FC, l.C⟩

/-- `p` is a **contact** of the pair `(x, j)` at the date `d`: a feasible pivot whose two legs give the raw value. -/
def Layer.Hits (l : Layer) (f : Factor) (d : Bool) (x j p : ℤ) : Prop := (l.FA x p ∧ l.FC p j) ∧ l.A d x p + l.C d p j = f.M d x j

/-- A listed high cell: the rectangle `X × Z` and its `Q` layers, "counting empty layers". -/
structure Cell where
  box : Box
  Q : ℕ
  layer : Fin Q → Layer

/-- What is assumed of a high cell of the raw factor `f`. -/
structure Cell.Good (c : Cell) (f : Factor) : Prop where
  /-- `X × Z` is a full rectangle of feasible pairs -/
  full : ∀ x j, c.box.Has x j → f.F x j
  some : 0 < c.Q
  first : ∀ γ, (c.layer γ).first.Good
  last : ∀ γ, (c.layer γ).last.Good
  /-- "any feasible concatenation of the legs is a physical candidate in `H`" -/
  offer : ∀ γ d x p j, c.box.Has x j → (c.layer γ).FA x p → (c.layer γ).FC p j → (c.layer γ).A d x p + (c.layer γ).C d p j ≤ f.M d x j
  /-- "coverage of every pair at each date on a fraction at least `1-η`, `η ≤ 1/100`" -/
  cover : ∀ d x j, c.box.Has x j → 100 * Nat.card {γ // ¬ ∃ p, (c.layer γ).Hits f d x j p} ≤ c.Q

/-- **The contacts that the computation of the paths returns**: `con d e γ` is the first contact in layer `γ` at the date `d` on the pair of the lower (`e = false`) or upper (`e = true`) diagonal path, or `none`.  At most one layer in twenty has none, for each of the four paths. -/
structure Contacts (c : Cell) (f : Factor) (B : Bool → Box) (con : Bool → Bool → Fin c.Q → Option ℤ) : Prop where
  right : ∀ d e γ, ∀ s ∈ con d e γ, IsLeast {p | (c.layer γ).Hits f d (if e then (B d).r₂ else (B d).r₁) (if e then (B d).c₂ else (B d).c₁) p} s
  many : ∀ d e, 20 * Nat.card {γ // con d e γ = none} ≤ c.Q

/-- The box is inside the rectangle `z`, "on feasible pairs only". -/
def Inside (F : ℤ → ℤ → Prop) (b z : Box) : Prop := ∀ x j, b.Has x j → F x j → z.Has x j

/-- The box does not meet the rectangle `z`, "on feasible pairs only". -/
def Misses (F : ℤ → ℤ → Prop) (b z : Box) : Prop := ∀ x j, b.Has x j → F x j → ¬ z.Has x j

/-- **The tests (7)**: on the four lines at the ends of `X × Z` the difference is constant along the box. -/
def Lines (D : Mat) (b z : Box) : Prop :=
  (∀ j, j = z.c₁ ∨ j = z.c₂ → ∃ c, ∀ x, b.r₁ ≤ x → x ≤ b.r₂ → D x j = c) ∧ ∀ x, x = z.r₁ ∨ x = z.r₂ → ∃ c, ∀ j, b.c₁ ≤ j → j ≤ b.c₂ → D x j = c

/-- **What has been tested at one factor**, for its two projected boxes `B false`, `B true`. -/
inductive Test (f : Factor) (B : Bool → Box) : Prop
  /-- "An ordinary factor gives a screen of its difference on each of `I_d × J_d`, on feasible pairs."  Also: a factor that did not change, a raw box that meets no listed term, a box inside a listed ordinary term. -/
  | plain : (∀ d, FlatOn f.F f.gain (B d)) → Test f B
  /-- "**Both date boxes in the same listed high cell.** Keep layers with all four contacts … For both dates screen the two differences on `I_d × P_d`, `P_d × J_d` in `A`, `C`." -/
  | same (c : Cell) (con : Bool → Bool → Fin c.Q → Option ℤ) : c.Good f → (∀ d, Inside f.F (B d) c.box) → Contacts c f B con →
      (∀ γ (s : Bool → Bool → ℤ), (∀ d e, con d e γ = some (s d e)) → ∀ d, FlatOn (c.layer γ).FA (c.layer γ).first.gain ⟨(B d).r₁, (B d).r₂, s d false, s d true⟩ ∧
        FlatOn (c.layer γ).FC (c.layer γ).last.gain ⟨s d false, s d true, (B d).c₁, (B d).c₂⟩) → Test f B
  /-- "**A listed high cell on one side, with the other box outside that cell**": the date `d` is a high side with the rectangle `z`; the other date has the ordinary test or is a high side of its own. -/
  | edge (d : Bool) (z : Box) : (∀ x j, z.Has x j → f.F x j) → Inside f.F (B d) z → Misses f.F (B !d) z → Lines f.gain (B d) z →
      (FlatOn f.F f.gain (B !d) ∨ ∃ z' : Box, (∀ x j, z'.Has x j → f.F x j) ∧ Inside f.F (B !d) z' ∧ Misses f.F (B d) z' ∧ Lines f.gain (B !d) z') → Test f B

end RangeLIS.Curve
