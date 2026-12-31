import RangeLIS.Curve.PRoleDefs

/-!
# The statements

**Paper:** `lem:sources`.

| text | here |
|---|---|
| "A slot lies in at most one role per depth besides a possible bottom suffix. A source visits `O(1+g+F)` roles"; "every physical group role has a contiguous list of names" | `NetGood`: all laws of P6 (`Net.Good`), with `m` roles at most over a slot and `g + m F` roles on a route |
| "The total number of roles is `O(g+r)` for `r` sources" | `roles_few`: at most `g + 2 r` |
| "At a tree depth sum the event counts of parent nodes, which are on disjoint slabs" | `roles_events`: the events of all roles together are at most `m` times those of the layer |
| (16), the initial calls | `SolveGood`, `price_16` |
| "For the full endpoint paths …"; "S1 gives consistency and order of all coincident cuts" | `TraceGood`: `Net.PathGood` of P6 |
| P6, "enumerate these group roles from event logs" | `AtGood` |
| "One precise rule for `h` sources …"; "The height is at most `⌈log_F(1+#sources)⌉`" | `LayerGood`: if no starting group has more than `F ^ t` sources, `t + 1` levels of rows are enough, and the top row |

**The exponent.**  `m` is the number of rows on a branch, the top row included (`t + 2`).  One bisection of P4 has `h + 1 ≤ lg n + 2` depths, and each depth calls the starting children once.  So the prices have the factor `(2 (lg n + 2)) ^ m`, and `P.unit n 0`, the factor of P4 itself, **once**: it does not multiply along the recursion.  `F`, `g`, `κ φ` are never multiplied along the recursion either: `m F` is a sum over the levels.
**What is not charged.**  A source without a request costs nothing: only the number of the requests, the events and the allowances of the roles occur.  (`allow` is over all roles; the allowance of a small group is `0`, and its visits are paid by the requests.)
**Contract.**  The services of the roles (`Nest.Served`) are assumed; they are the groups of the level below.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role Visit)
open RangeLIS.Curve.Low (scores)
open DynLIS.CubeOuter (Price lg)

/-- The laws of the roles that P6 uses. -/
def NetGood : Prop := ∀ (W : Field) (m F : ℕ) (N : Nest m) (w y lo hi : ℤ), W.Good lo hi → N.Ok W w y lo hi → N.Below F → (N.roles.map Role.id).Nodup →
  (N.net W y lo hi).Good m (N.width + m * F)

def RolesFew : Prop := ∀ (W : Field) (m F : ℕ) (N : Nest m) (w y lo hi : ℤ), N.Ok W w y lo hi → N.Below F → lo ≤ hi → (N.roles.length : ℤ) ≤ N.width + 2 * (hi - lo + 1)

/-- The sum over all roles of the events in their slabs. -/
def RolesEvents : Prop := ∀ (W : Field) (m : ℕ) (N : Nest m) (w y lo hi : ℤ), N.Ok W w y lo hi → (N.roles.map fun r => W.count r.x r.y).sum ≤ m * W.count w y

/-- What the programs of P5 read is right. -/
structure Tools.Good {ν : Type} (T : Tools ν) (W : Field) (lo hi : ℤ) (κ : ℕ) : Prop where
  ends : T.d = W.d ∧ T.e = W.e
  low : ∀ i, lo ≤ i → i ≤ hi → (T.low i).val = (W.p i).2 ∧ (T.low i).cost ≤ κ

/-- The factor of the recursion: twice the number of depths of a bisection, once for each level. -/
def levels (n m : ℕ) : ℕ := (2 * (lg n + 2)) ^ m

/-- **(16)**: the true changes at the last cut on ordered intervals, for all sources of a layer or of a starting tree.  Proved: `solveGood` in `PSolve.lean`. -/
def SolveGood (P : Price) : Prop := ∀ (ν : Type) [Inhabited ν] (W : Field) (T : Tools ν) (Note : Role → ℤ → ℤ → ν → Prop) (PG : Role → ℕ) (κ φ n b h m F : ℕ) (N : Nest m) (w y lo hi : ℤ),
  1 ≤ F → W.Good lo hi → N.Ok W w y lo hi → N.Below F → T.Good W lo hi κ → N.Served W Note κ φ T.desk PG → W.e - W.d < 2 ^ b → b ≤ lg n + 1 → h ≤ lg n + 1 →
  ∀ L : List (ℤ × ℤ × ℤ), L.length < 2 ^ h → L.Pairwise (fun p q => p.1 ≤ q.1 ∧ p.2.2 ≤ q.2.1) → (∀ q ∈ L, (lo ≤ q.1 ∧ q.1 ≤ hi) ∧ (W.p q.1).2 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ W.e) →
  let r := N.solveT T b h L
  List.Forall₂ (fun q A => Runs (fun x => scores W.now W.p y q.1 x - scores W.P W.p y q.1 x) q.2.1 q.2.2 A) L r.val ∧
    r.cost ≤ P.unit n 0 * levels n m * ((κ + 1) * (φ + 1) * ((1 + N.width + m * F) * (L.length + W.count w y + 1)) + N.allow PG)

/-- **The full endpoint paths** of ordered pairs at the date, for a list of any length: the path operation of P6, with the price of (16).  Proved: `traceGood` in `PTrace.lean`. -/
def TraceGood (P : Price) : Prop := ∀ (ν : Type) [Inhabited ν] (W : Field) (T : Tools ν) (Note : Role → ℤ → ℤ → ν → Prop) (PG : Role → ℕ) (old : ℤ → ℤ → Steps ℤ) (κ φ n b h m F : ℕ) (N : Nest m) (w y lo hi : ℤ),
  1 ≤ F → W.Good lo hi → N.Ok W w y lo hi → N.Below F → T.Good W lo hi κ → N.Served W Note κ φ T.desk PG → W.e - W.d < 2 ^ b → b ≤ lg n + 1 → (hi + W.e) - (lo + W.d) + 1 < 2 ^ h → h ≤ lg n + 1 →
  (∀ i j, lo ≤ i → i ≤ hi → (W.p i).2 ≤ j → j ≤ W.e → (old i j).val = scores W.P W.p y i j ∧ (old i j).cost ≤ κ) →
  (N.net W y lo hi).PathGood W.now Note (N.tracesT T old b h) (P.unit n 0 * levels n m * ((κ + 1) * (φ + 1) * (1 + N.width + m * F)))
    (P.unit n 0 * levels n m * ((κ + 1) * (φ + 1) * ((1 + N.width + m * F) * (W.count w y + 1)) + N.allow PG))

/-- **The roles over a slot.** -/
def AtGood : Prop := ∀ (W : Field) (m f : ℕ) (N : Nest m) (w y lo hi : ℤ) (n F : ℕ), W.Good lo hi → N.Ok W w y lo hi → N.Below F → (N.roles.map Role.id).Nodup → N.width < 2 ^ f → F ≤ 2 ^ f → f ≤ lg n + 1 →
  (N.net W y lo hi).AtGood (N.atT f) m (4 * (lg n + 2))

/-- **The trees of a layer.**  `a k … top k` are the sources of the slots from the cut before to `cut k`, at most `F ^ t` of them.  The identifiers are smaller than `2 r + g + 2`, so they are places of an array.  Proved: `layerGood` in `PLayer.lean`. -/
def LayerGood (P : Price) : Prop := ∀ (W : Field) (slot : ℤ → Steps ℤ) (κ F t g : ℕ) (w : ℤ) (cut a : ℕ → ℤ) (n₁ : ℤ), 2 ≤ F → W.Good (a g) n₁ → a g ≤ n₁ → a 0 ≤ n₁ + 1 → (∀ i, a g ≤ i → i ≤ n₁ → (slot i).val = (W.p i).1 ∧ (slot i).cost ≤ κ) →
  w ≤ cut 0 → (∀ k < g, cut k < cut (k + 1) ∧ a (k + 1) ≤ a k) → (∀ k ≤ g, ∀ i, a k ≤ i → i ≤ top n₁ a k → west w cut k ≤ (W.p i).1 ∧ (W.p i).1 ≤ cut k) → (∀ k ≤ g, top n₁ a k - a k + 1 ≤ F ^ t) →
  let r := layerT slot F (t + 1) w g cut a n₁
  (r.val.Ok W w (cut g) (a g) n₁ ∧ r.val.Below F ∧ r.val.width = g) ∧ ((r.val.roles.map Role.id).Nodup ∧ ∀ x ∈ r.val.roles, (x.id : ℤ) < 2 * (n₁ - a g + 1) + g + 1) ∧
    (r.cost : ℤ) ≤ P.unit 0 0 * ((κ + 1) * (g + (n₁ - a g + 1) + 1))

end RangeLIS.Curve.Pass
