import RangeLIS.PaperText.DLayerDefs

/-!
# The procedure `Legs(c, ±)` and the searches (A) and (B) of Section "A local event"

The procedure is written as a function on the mathematical objects: which questions are asked, at which columns,
and what is returned.  A binary search is `first Q a b`; it is correct because the answers are "no up to some `t`
and yes from there on", which is proved for each search.  All best rows are those of the state `↑`, the one that
has the point `c`.  An interval is a pair `(x₁,x₂)`, and it is empty if `x₂ < x₁`.
-/

namespace RangeLIS.PaperText.Legs

variable {M Y r : ℕ}

/-- The result of a binary search: the first `t ∈ [a,b]` with the answer yes, or `b+1`. -/
noncomputable def first (Q : ℕ → Prop) (a b : ℕ) : ℕ := by
  classical exact if h : ∃ t, a ≤ t ∧ t ≤ b ∧ Q t then Nat.find h else b + 1

/-- The value of row `s` at column `t` for source `i` in the maximum (step) of strip `ν`. -/
def val (p : Fin r → Pair) (Γ : ℕ → Staircase M Y) (P : Finset Pair) (ν : ℕ) (i : Fin r) (t s : ℕ) : ℤ :=
  dd p Γ P (ν - 1) i s + KK p Γ P ν s t

/-- `θ_κ(i)` in strip `ν` for the points `P`; the node is `[s₁,s₂]` with the halves `[s₁,m]`, `[m+1,s₂]`. -/
noncomputable def th (p : Fin r → Pair) (Γ : ℕ → Staircase M Y) (P : Finset Pair) (ν : ℕ) (s₁ m s₂ : ℕ)
    (i : Fin r) : ℕ∞ := theta (Γ (ν - 1)) (Γ ν) (val p Γ P ν i) s₁ m s₂

/-- Search (A) in strip `ν₀`: `t₀,t₁` are the ends of `{t : c ≤ Γ_{ν₀}(t)}`. -/
noncomputable def searchA (Fu : ℕ → Prop) (B : ℕ → ℕ → Prop) (r₀ r₁ : ℕ → ℕ) (t₀ t₁ : ℕ) : ℕ × ℕ :=
  let a := first (Low Fu B r₀ t₁) t₀ t₁
  let b := first (High Fu B r₁ t₁) t₀ t₁
  if a < b then (first Fu a t₁, b - 1) else (1, 0)

/-- Search (B) in a later strip: the weights change on the rows `[x₁,x₂]`; the columns are `[τ₀,τ₁]`. -/
noncomputable def searchB (B : ℕ → ℕ → Prop) (x : ℕ × ℕ) (τ₀ τ₁ : ℕ) : ℕ × ℕ :=
  let a := first (fun t => ∀ s, B t s → x.1 ≤ s) τ₀ τ₁
  let b := first (fun t => ∃ s, B t s ∧ x.2 < s) τ₀ τ₁
  if a < b then (a, b - 1) else (1, 0)

/-- The first and the last column `t` with `u ≤ Γ(t)`. -/
noncomputable def colLo (Γ : Staircase M Y) (u : Pair) : ℕ := first (fun t => u ≤ Γ t) 0 (M + Y)
@[inherit_doc colLo] noncomputable def colHi (Γ : Staircase M Y) (u : Pair) : ℕ :=
  first (fun t => ¬ u ≤ Γ t) (colLo Γ u) (M + Y) - 1

/-- The intervals `H_i` of the procedure after strip `ν₀ + k`.  `P` is the set of points without `c`. -/
noncomputable def legsH (p : Fin r → Pair) (Γ : ℕ → Staircase M Y) (P : Finset Pair) (c : Pair)
    (r₀ r₁ : ℕ → ℕ) (ν₀ : ℕ) : ℕ → Fin r → ℕ × ℕ
  | 0, i =>
      if p i ≺ c then
        searchA (Full (Γ (ν₀ - 1)) (Γ ν₀) (strip p Γ P ν₀) c)
          (fun t => Best (rowsA p Γ ν₀ i t) (val p Γ (insert c P) ν₀ i t)) r₀ r₁
          (colLo (Γ ν₀) c) (colHi (Γ ν₀) c)
      else (1, 0)
  | k + 1, i =>
      let x := legsH p Γ P c r₀ r₁ ν₀ k i
      if x.1 ≤ x.2 then
        searchB (fun t => Best (feas (p i) (Γ (ν₀ + k)) (Γ (ν₀ + k + 1)) t)
            (val p Γ (insert c P) (ν₀ + k + 1) i t)) x
          (colLo (Γ (ν₀ + k + 1)) (p i)) (colHi (Γ (ν₀ + k + 1)) (p i))
      else (1, 0)

/-- The second leg `b_i(z) = ch(p_i,(M,z))`. -/
def secondLeg (p : Fin r → Pair) (P : Finset Pair) (i : Fin r) (z : ℤ) : ℤ := ch P (p i) ((M : ℤ), z)

/-- The nodes of the balanced binary tree over the rows `0,…,N`: `IsNode N k s₁ s₂` says that `[s₁,s₂]` is a
node of depth `k`.  The halves of `[s₁,s₂]` are `[s₁,m]` and `[m+1,s₂]` with `m = ⌊(s₁+s₂)/2⌋`. -/
inductive IsNode (N : ℕ) : ℕ → ℕ → ℕ → Prop
  | root : IsNode N 0 0 N
  | left {k s₁ s₂ : ℕ} (h : IsNode N k s₁ s₂) (hlt : s₁ < s₂) : IsNode N (k + 1) s₁ ((s₁ + s₂) / 2)
  | right {k s₁ s₂ : ℕ} (h : IsNode N k s₁ s₂) (hlt : s₁ < s₂) : IsNode N (k + 1) ((s₁ + s₂) / 2 + 1) s₂

end RangeLIS.PaperText.Legs
