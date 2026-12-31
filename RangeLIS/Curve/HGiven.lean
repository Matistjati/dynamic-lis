import RangeLIS.Curve.HSums
import RangeLIS.Curve.HData

/-!
# Letter H: what the text gives instead of budgets (definitions only)

**Paper:** `thm:ordered-maxima`.

| words of H, "H. Statement" | here |
|---|---|
| "inputs `ω_i(x)` for `l_i ≤ x ≤ e`. The lower clips `l_i ∈ [d,e]` do not decrease" | `Group.dom l`, `Group.Low` |
| "a sequence between the two through families with the same clips and increasing differences … Each of the `k` steps adds one sign of a unit on a mask of pairs `(i,x)` in the feasible domain" | `Way (G.dom l) k f̂ f` |
| (from Lemma 4.2 of the second text) "or uses … signed masks on disjoint intervals of the names, one per interval" | the list `ps` in `Way.step`; every mask counts for `k` |
| "the difference `ω_i - ω̂_i` there by runs. Several requests may share one such list. Let `h` count the input listing work and internal absolute variation, counting each shared list once" | `Group.Shared ls h` |
| "at most `c_γ` point events between the reference and the requested date" | `Path` of length `c_γ` for each of the two legs |
| "polylogarithmically many terms at a node of a logarithmic depth tree of height intervals, with disjoint intervals at a depth and `X, Z` contained in the node's interval" | `Tree`, `Group.InTree`: `n` depths, at most `m` layers at a node |

**The clips.**  The matrices of a `Group` are full.  Below `l_i` the weights are continued with the slope `Λ`: `f_i(x) = f_i(l_i) - Λ (l_i - x)`, and a leg never falls by more than `Λ` in one step of the site.  Then no site below `l_i` is better than `l_i`, so a maximum over `X` is the one over `X_i = X ∩ [l_i, e]` (`HWeights.lean`), for **every** pivot, also outside `Q_i`; the suffixes `Q_i` are not needed as domains.
That the continued weights have increasing differences is proved in `HClip.lean`.  The families between the two dates are only taken on the real domain, so nothing is asked of their size ("irrespective of intermediate weight magnitudes").  Without clips take `l_i = d`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.BelowHalf.Meet (Rising Mat Shape)

/-- **The way of the weights**: `k` signed unit masks; after every step the matrix has increasing differences on `S`.  One step may use several masks, each on its own interval of rows. -/
inductive Way (S : Shape) : ℕ → Mat → Mat → Prop
  | refl {M : Mat} : Rising S M → Way S 0 M M
  | step {k : ℕ} {M M' M'' : Mat} (ps : List (ℤ × ℤ)) : Way S k M M' → (∀ w ∈ ps, OneStep (rowsOf S w.1 w.2) M' M'') →
      (∀ i x, S.Feas i x → (∀ w ∈ ps, ¬(w.1 ≤ i ∧ i ≤ w.2)) → M'' i x = M' i x) → Rising S M'' → Way S (k + ps.length) M M''

/-- A tree of height intervals: the depth and the interval of the node of each layer. -/
structure Tree (ι : Type) where
  dep : ι → ℕ
  (lo hi : ι → ℤ)

variable {ι : Type}

/-- The real domain of the weights: the row `i` has the sites `l_i, …, e`. -/
def Group.dom (G : Group ι) (l : ℤ → ℤ) : Shape := ⟨0, G.b, G.e + 1, l⟩

/-- The lower clips, and the steep continuation below them. -/
structure Group.Low (G : Group ι) (l : ℤ → ℤ) (Λ : ℤ) : Prop where
  rng : ∀ i, 0 ≤ i → i < G.b → G.d ≤ l i ∧ l i ≤ G.e
  up : ∀ i i', 0 ≤ i → i ≤ i' → i' < G.b → l i ≤ l i'
  f : ∀ i x, 0 ≤ i → i < G.b → G.d ≤ x → x < l i → G.f i x = G.f i (l i) - Λ * (l i - x)
  fh : ∀ i x, 0 ≤ i → i < G.b → G.d ≤ x → x < l i → G.fh i x = G.fh i (l i) - Λ * (l i - x)
  leg : ∀ c ∈ G.vis, ∀ x p, (G.box c).x0 ≤ x → x < (G.box c).x1 → (G.box c).p0 ≤ p → p ≤ (G.box c).p1 → (G.leg c).A0 x p - Λ ≤ (G.leg c).A0 (x + 1) p

/-- The supplied corrections, in shared lists: the requests `w.1, …, w.2` have the same supplied sites and the same correction there.  A list costs one and its variation. -/
structure Group.Shared (G : Group ι) (ls : List (ℤ × ℤ)) (h : ℕ) : Prop where
  cover : ∀ i, 0 ≤ i → i < G.b → ∃ w ∈ ls, w.1 ≤ i ∧ i ≤ w.2
  same : ∀ w ∈ ls, ∀ i, 0 ≤ i → i < G.b → w.1 ≤ i → i ≤ w.2 → (G.dl i = G.dl w.1 ∧ G.dh i = G.dh w.1) ∧ ∀ x, G.dl i ≤ x → x ≤ G.dh i → G.f i x - G.fh i x = G.f w.1 x - G.fh w.1 x
  sum : sumL ls (fun w => 1 + vary (fun x => G.f w.1 x - G.fh w.1 x) (G.dl w.1) (G.dh w.1)) ≤ h

open Classical in
/-- The layers in the tree: `n` depths, at most `m` layers at one node. -/
structure Group.InTree (G : Group ι) (T : Tree ι) (n m : ℕ) : Prop where
  deep : ∀ c ∈ G.vis, T.dep c < n
  inside : ∀ c ∈ G.vis, (T.lo c ≤ (G.box c).x0 ∧ (G.box c).x1 ≤ T.hi c) ∧ T.lo c ≤ (G.box c).z0 ∧ (G.box c).z1 ≤ T.hi c
  apart : ∀ c ∈ G.vis, ∀ c' ∈ G.vis, T.dep c = T.dep c' → (T.lo c = T.lo c' ∧ T.hi c = T.hi c') ∨ T.hi c < T.lo c' ∨ T.hi c' < T.lo c
  few : ∀ c ∈ G.vis, (G.vis.filter fun c' => T.dep c' = T.dep c ∧ T.lo c' = T.lo c ∧ T.hi c' = T.hi c).length ≤ m

/-- The events of the layers: `cc c` masks on the first and on the second leg, from the reference to the requested date. -/
def Group.Events (G : Group ι) (cc : ι → ℕ) : Prop := ∀ c ∈ G.vis, Path (G.box c).sites (cc c) (G.leg c).A0 (G.leg c).A ∧ Path (G.box c).ends (cc c) (G.leg c).C0 (G.leg c).C

end RangeLIS.Curve.High
