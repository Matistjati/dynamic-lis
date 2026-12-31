import RangeLIS.Curve.PProg
import RangeLIS.CubeOuter.Contracts

/-!
# P3 and P4: the statements

**Paper:** `lem:frozen`, `lem:group-line`, `lem:row`.

| text | here |
|---|---|
| P3, "Then for (13) we can return all runs on `J` of `G_i^t - G_i^u`"; "The sums of their internal variations is at most `2(k+c)`" | `LineGood` |
| P4, (15): "one can find the true output change since `u` on all `J` and recover the canonical paths at their ends" for `≲ (1+g)(b+D) + Σ_G P'_G` | `RowGood` |
| the same for `b` ordered points, with their values; "including the contacts needed in S2" | `RowPointsGood`; `PWalker.lean` makes the field `path` of `Walker.Good` from it |
| P3, "For a **single name** … on the whole line"; "Coalesce before sending it on. Thus the next group still receives at most `O(a)` signed intervals … even after passing very many groups" | `LegGood` |
| D4, "One adoption", the passages of all sources | `AdoptGood` |

**Prices.**  `P.unit n 0 = c · lg n ^ e` with `c`, `e` fixed for all data; `n` bounds the number of labels and the length of the list.  `κ` (one item in a service) and `φ` (flags for each event) multiply the lengths and the events.
The allowances `PG k` of the groups are only added over the groups of the row, and multiplied by `P.unit n 0`: there is no product of two allowances, no `b · PG k`, and no `κ · PG k`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf.Store (Splits)

/-! ### P3 -/

/-- A right request for a line: `I = x₀ … x₁` has the least site of every exit in `J = j₀ … j₁`. -/
structure Row.Wants (R : Row) (k : ℕ) (q : Ask) : Prop where
  name : R.a k ≤ q.i ∧ q.i ≤ R.n₁
  sites : R.l q.i ≤ q.x₀ ∧ q.x₀ ≤ q.x₁ ∧ q.x₁ ≤ R.e
  exits : R.l q.i ≤ q.j₀ ∧ q.j₀ ≤ q.j₁ ∧ q.j₁ ≤ R.e
  /-- "For every `j ∈ J` the least site for `G_i^t(j)` belongs to `I`" -/
  holds : ∀ j x, q.j₀ ≤ j → j ≤ q.j₁ → R.From k q.i j x → q.x₀ ≤ x ∧ x ≤ q.x₁
  runs : Splits (R.turn k q.i) q.x₁ q.x₀ q.runs

/-- "Here the names and the two lists of intervals are each nondecreasing … with shared endpoints." -/
def Ask.Before (p q : Ask) : Prop := p.i ≤ q.i ∧ p.x₁ ≤ q.x₀ ∧ p.j₁ ≤ q.j₀

/-- **P3, one group.**  Proved: `lineGood` in `PLine.lean`. -/
def LineGood (P : Price) : Prop := ∀ (ν : Type) (R : Row) (Note : ℤ → ℤ → ν → Prop) (k κ φ D c PG n d : ℕ) (Q : Desk ν), R.Good D → k < R.g → Q.Good R Note k κ φ D c PG →
  R.e - R.d < 2 ^ d → d ≤ lg n + 1 →
  ∀ L : List Ask, L.Pairwise Ask.Before → (∀ q ∈ L, R.Wants k q) →
  let r := lineT Q d L
  List.Forall₂ (fun q A => Runs (R.turn (k + 1) q.i) q.j₀ q.j₁ A) L r.val ∧ (r.val.map List.length).sum ≤ L.length + 2 * D ∧
    r.cost ≤ P.unit n 0 * ((κ + 1) * (φ + 1) * (L.length + (L.map fun q => R.weight k q.i q.x₀ q.x₁ q.runs).sum + D + c + 1) + PG)

/-! ### P4 -/

/-- **The least path** of the name `i` to the height `j` at the last cut, by its heights at the cuts `0 … g`: "backtrack by least predecessors"; the lower clip where the name has not begun. -/
structure Row.IsPath (R : Row) (i j : ℤ) (p : List ℤ) : Prop where
  length : p.length = R.g + 1
  last : p.getD R.g 0 = j
  back : ∀ k < R.g, R.a k ≤ i → R.From k i (p.getD (k + 1) 0) (p.getD k 0)
  rest : ∀ k < R.g, i < R.a k → p.getD k 0 = R.l i

/-- The notes of the `g` edges of a path: right for every group that the name passes. -/
structure Row.Noted {ν : Type} [Inhabited ν] (R : Row) (Note : ℕ → ℤ → ℤ → ν → Prop) (i : ℤ) (p : List ℤ) (N : List ν) : Prop where
  length : N.length = R.g
  right : ∀ k < R.g, R.a k ≤ i → Note k (p.getD k 0) (p.getD (k + 1) 0) (N.getD k default)

/-- "`b ≥ 1` requests `(i, J)`, ordered by both coordinates, each `J` a feasible terminal interval." -/
structure Row.Reqs (R : Row) (L : List Req) : Prop where
  order : L.Pairwise fun p q => p.i ≤ q.i ∧ p.j₁ ≤ q.j₀
  mem : ∀ q ∈ L, (R.a R.g ≤ q.i ∧ q.i ≤ R.n₁) ∧ q.l = R.l q.i ∧ R.l q.i ≤ q.j₀ ∧ q.j₀ ≤ q.j₁ ∧ q.j₁ ≤ R.e

/-- **P4, (15).**  Proved: `rowGood` in `PGood.lean`. -/
def RowGood (P : Price) : Prop := ∀ (ν : Type) [Inhabited ν] (R : Row) (C : Crew ν) (Note : ℕ → ℤ → ℤ → ν → Prop) (κ φ D n d h : ℕ) (c PG P₀ : ℕ → ℕ), R.Good D → C.Good R Note κ φ D c PG P₀ → (∀ k < R.g, c k ≤ D) →
  R.e - R.d < 2 ^ d → d ≤ lg n + 1 → h ≤ lg n + 1 →
  ∀ L : List Req, L.length < 2 ^ h → R.Reqs L →
  let r := rowT C R.g d h L
  List.Forall₂ (fun q w => Runs (R.turn R.g q.i) q.j₀ q.j₁ w.runs ∧ (R.IsPath q.i q.j₀ w.low ∧ R.Noted Note q.i w.low w.lowN) ∧ R.IsPath q.i q.j₁ w.high ∧ R.Noted Note q.i w.high w.highN) L r.val ∧
    (r.val.map fun w => w.runs.length).sum ≤ L.length + 2 * D ∧
    r.cost ≤ P.unit n 0 * ((κ + 1) * (φ + 1) * ((R.g + 1) * (L.length + D + 1)) + ∑ k ∈ Finset.range R.g, PG k + ∑ k ∈ Finset.range (R.g + 1), P₀ k)

/-- Ordered points `(i, l_i, j)` through a row: the name and the heights of its least path at the cuts `0 … g`; a note for the first factor (the family at the cut 0, an ordinary factor) and for each group; the true value.  `old` reads the profiles at `u` at the last cut. -/
def rowPointsT {ν : Type} [Inhabited ν] (C : Crew ν) (old : ℤ → ℤ → Steps ℤ) (g d h : ℕ) (L : List (ℤ × ℤ × ℤ)) : Steps (List (List ℤ × List ν × ℤ)) := do
  let A ← Steps.mapL (fun x : ℤ × ℤ × ℤ => (⟨x.1, x.2.1, x.2.2, x.2.2⟩ : Req)) L
  let W ← rowT C g d h A
  let V ← Steps.traverseL (fun x : ℤ × ℤ × ℤ => old x.1 x.2.2) L
  joinWayT L W V
where
  joinWayT : List (ℤ × ℤ × ℤ) → List (Way ν) → List ℤ → Steps (List (List ℤ × List ν × ℤ))
    | x :: L, w :: W, v :: V => do
      Steps.tick
      let r ← joinWayT L W V
      return (x.1 :: w.low, default :: w.lowN, v + headV w.runs) :: r
    | _, _, _ => do Steps.tick; return []

/-- **P4 for points** (proved: `rowPointsGood` in `PGood.lean`): "ordered points … is passed through a row with the right values".  The price on `b` points is `κ' (b + 1) + ρ` with `κ' ≲ κ φ (1 + g)` and `ρ ≲ κ φ (1 + g) D + Σ_G P'_G`.
**The factor `1 + g` for each point.**  Only the compressed lists of S5 may use it (`thinScreen`, `thinκ` in `STreeDefs.lean`, `STreeGood.lean`): they have at most `≲ 1 + D` members, and an original box costs `thinκ`, which is a power of the logarithm.  Whoever calls this program on a list of the original length pays `g b`, and this is not in the text.  Therefore the `κ` of the next level has no `g`. -/
def RowPointsGood (P : Price) : Prop := ∀ (ν : Type) [Inhabited ν] (R : Row) (C : Crew ν) (Note : ℕ → ℤ → ℤ → ν → Prop) (old : ℤ → ℤ → Steps ℤ) (κ φ D n d h : ℕ) (c PG P₀ : ℕ → ℕ), R.Good D → C.Good R Note κ φ D c PG P₀ → (∀ k < R.g, c k ≤ D) →
  (∀ i j, (R.shape R.g).Feas i j → (old i j).val = R.F R.g false i j ∧ (old i j).cost ≤ κ) →
  R.e - R.d < 2 ^ d → d ≤ lg n + 1 → h ≤ lg n + 1 →
  ∀ L : List (ℤ × ℤ × ℤ), L.length < 2 ^ h → L.Pairwise (fun x y => x.1 ≤ y.1 ∧ x.2.2 ≤ y.2.2) → (∀ x ∈ L, x.2.1 = R.l x.1 ∧ (R.shape R.g).Feas x.1 x.2.2) →
  let r := rowPointsT C old R.g d h L
  List.Forall₂ (fun x a => ∃ p N, a.1 = x.1 :: p ∧ a.2.1 = default :: N ∧ R.IsPath x.1 x.2.2 p ∧ R.Noted Note x.1 p N ∧ a.2.2 = R.F R.g true x.1 x.2.2) L r.val ∧
    r.cost ≤ P.unit n 0 * ((κ + 1) * (φ + 1) * ((R.g + 1) * (L.length + D + 1)) + ∑ k ∈ Finset.range R.g, PG k + ∑ k ∈ Finset.range (R.g + 1), P₀ k)

/-! ### One name, and all names one by one -/

/-- A source with its route: the groups after its first cut, and the change of its profile there (`[(l, e, 0)]` for "zero input"). -/
structure Leg (ν : Type) where
  i : ℤ
  l : ℤ
  e : ℤ
  route : List (Desk ν)
  start : List Piece

/-- `s` is the only name of the row `R`, whose groups are its route; at most `H` events in the period, on the whole route and on every group. -/
structure Leg.Good {ν : Type} (s : Leg ν) (R : Row) (Note : ℕ → ℤ → ℤ → ν → Prop) (κ φ H : ℕ) (PG : ℕ → ℕ) : Prop where
  row : R.Good H
  only : R.n₁ = s.i ∧ (∀ k, R.a k = s.i) ∧ R.l s.i = s.l ∧ R.e = s.e
  start : Runs (R.turn 0 s.i) s.l s.e s.start
  route : s.route.length = R.g ∧ ∀ k (hk : k < s.route.length), ∃ c ≤ H, (s.route[k]).Good R (Note k) k κ φ H c (PG k)

/-- **P3 for a single name, through its whole route** (proved: `legGood` in `PLeg.lean`): at every cut all runs of the change, at most `2 H + 1` of them, and the price is a sum over the groups. -/
def LegGood (P : Price) : Prop := ∀ (ν : Type) (s : Leg ν) (R : Row) (Note : ℕ → ℤ → ℤ → ν → Prop) (κ φ H n d : ℕ) (PG : ℕ → ℕ), s.Good R Note κ φ H PG → R.e - R.d < 2 ^ d → d ≤ lg n + 1 →
  let r := legT d s.i s.l s.e s.route s.start
  r.val.length = R.g + 1 ∧ (∀ k ≤ R.g, Runs (R.turn k s.i) s.l s.e (r.val.getD k []) ∧ (r.val.getD k []).length ≤ 2 * H + 1) ∧
    r.cost ≤ P.unit n 0 * ∑ k ∈ Finset.range R.g, ((κ + 1) * (φ + 1) * (H + 1) + PG k) + 1

/-- All sources of a layer, one after the other. -/
def adoptT {ν : Type} (d : ℕ) (A : List (Leg ν)) : Steps (List (List (List Piece))) := Steps.traverseL (fun s => legT d s.i s.l s.e s.route s.start) A

/-- **The passages of one adoption or private capture** (proved: `adoptGood` in `PLeg.lean`): a sum over the incidences of sources and groups, (28). -/
def AdoptGood (P : Price) : Prop := ∀ (ν : Type) (A : List (Leg ν)) (R : Leg ν → Row) (Note : Leg ν → ℕ → ℤ → ℤ → ν → Prop) (κ φ H n d : ℕ) (PG : Leg ν → ℕ → ℕ), (∀ s ∈ A, s.Good (R s) (Note s) κ φ H (PG s) ∧ (R s).e - (R s).d < 2 ^ d) → d ≤ lg n + 1 →
  (adoptT d A).cost ≤ P.unit n 0 * ((A.map fun s => ∑ k ∈ Finset.range (R s).g, ((κ + 1) * (φ + 1) * (H + 1) + PG s k)).sum + A.length + 1)

end RangeLIS.Curve.Pass
