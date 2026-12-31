import RangeLIS.Curve.RDefs

/-!
# T3: values and first contacts at any date, from one endpoint of a life (definitions only)

**Paper:** `lem:endpoints`.

Source: T3 "A high cell from either life endpoint".

"At either the birth or the retirement of a high cell one can prepare … a raw restricted solver for that endpoint `v` … Obtain direct scores and first pivots for any restriction to an interval of pivots …  For an ordered list of pairs solve each layer separately at `s`.  Ignore pairs having no eligible pivot in that layer.  The first maximizing pivot **of the layer** is monotone on the rest by H1, even if the layer misses the true value.
Bisect this sublist by index and constrain the eligible pivots of each midpoint between solved neighbors …  Screen `A_s - A_v` and `C_s - C_v` at its given `x, j` and on each interval of pivots …  On a success for both differences the old restricted oracle plus the two constants is exact.  At a singleton read both legs if necessary … take the first tie."

| text | here |
|---|---|
| one layer at the endpoint `v` | `Fixed`: the pivots `p₀ … p₁` in the order of their heights, the first pivot `lo x` with height `≥ x`, the last pivot `hi j` with height `≤ j`, the restricted oracle `ask x j l r` for the maximum of `A_v(x, p) + C_v(p, j)` over `l ≤ p ≤ r` and its least place |
| `A_s - A_v`, `C_s - C_v` with their screens and ordered points | two `Screen`s, for the rows `x` and columns `p`, and for the rows `p` and columns `j` |
| "bisecting the flagged intervals gives ordered lists again" | `bidsT`: all midpoints of one depth at once, `batchT` over the depths of the pivot intervals |
| "Bisect this sublist by index" | `roundT`, `solveT`: `batchT` over the depths of the list |
| "Ignore pairs having no eligible pivot in that layer" | `atT`: the answer `none` |

**The direction of time does not occur.**  `v` is the date of the solver and `s` the requested date; nothing says which is earlier.  So the same program goes forward from a birth and "works backwards when `v` is the retirement".
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps

/-- One layer at the endpoint `v` of the life. -/
structure Fixed where
  p₀ : ℤ
  p₁ : ℤ
  /-- halvings that are enough for the pivots -/
  d : ℕ
  lo : ℤ → Steps ℤ
  hi : ℤ → Steps ℤ
  ask : ℤ → ℤ → ℤ → ℤ → Steps (ℤ × ℤ)

/-- A pair `(x, j)` with an interval `l … r` of pivots. -/
structure Bid where
  x : ℤ
  j : ℤ
  l : ℤ
  r : ℤ

/-- Value and pivot; the greater value wins, and the first on a tie. -/
def betterT (a b : ℤ × ℤ) : Steps (ℤ × ℤ) := do
  tick
  if a.1 < b.1 then return b else return a

/-! ### The midpoints of one depth -/

/-- What becomes of the intervals, from the two tests and the two points of each. -/
def pickTurnT (L : Fixed) : List Bid → List (Option ℤ) → List (Option ℤ) → List ℤ → List ℤ → Steps (List (Turn Bid (ℤ × ℤ) Unit))
  | a :: K, u :: U, v :: V, y :: Y, z :: Z => do
    tick
    let R ← pickTurnT L K U V Y Z
    match u, v with
    | some c, some c' => do
      let o ← L.ask a.x a.j a.l a.r
      return .done (o.1 + c + c', o.2) :: R
    | _, _ =>
      if a.l = a.r then do
        let o ← L.ask a.x a.j a.l a.r
        return .done (o.1 + y + z, o.2) :: R
      else return .split ⟨a.x, a.j, a.l, (a.l + a.r) / 2⟩ ⟨a.x, a.j, (a.l + a.r) / 2 + 1, a.r⟩ () :: R
  | _, _, _, _, _ => do tick; return []

/-- One depth: both screens once, both lists of points once. -/
def pickRoundT (L : Fixed) (QA QC : Screen) (K : List Bid) : Steps (List (Turn Bid (ℤ × ℤ) Unit)) := do
  let BA ← mapL (fun a : Bid => (⟨a.x, a.x, a.l, a.r⟩ : Box)) K
  let BC ← mapL (fun a : Bid => (⟨a.l, a.r, a.j, a.j⟩ : Box)) K
  let PA ← mapL (fun a : Bid => (a.x, a.l)) K
  let PC ← mapL (fun a : Bid => (a.l, a.j)) K
  let U ← QA.test BA
  let V ← QC.test BC
  let Y ← QA.points PA
  let Z ← QC.points PC
  pickTurnT L K U V Y Z

/-- **The maxima of ordered pairs, each on its own interval of pivots**, the intervals in order. -/
def bidsT (L : Fixed) (QA QC : Screen) (K : List Bid) : Steps (List (ℤ × ℤ)) :=
  batchT (pickRoundT L QA QC) (fun _ => betterT) (L.d + 1) K

/-! ### The list of pairs by halving -/

/-- A sublist of the pairs, each with its eligible pivots `lo … hi`, and the bracket from the solved neighbours. -/
structure Batch where
  qs : List Bid
  l : ℤ
  r : ℤ

/-- The middle pair of every sublist, on the eligible pivots inside the bracket. -/
def midsT : List Batch → Steps (List Bid)
  | [] => do tick; return []
  | b :: B => do
    tick
    let n ← lenL b.qs
    let D ← dropL (n / 2) b.qs
    let R ← midsT B
    match D with
    | [] => return R
    | q :: _ => return ⟨q.x, q.j, max b.l q.l, min b.r q.r⟩ :: R

/-- The two halves of every sublist around its solved middle pair. -/
def roundTurnT : List Batch → List (ℤ × ℤ) → Steps (List (Turn Batch (List (ℤ × ℤ)) (ℤ × ℤ)))
  | [], _ => do tick; return []
  | b :: B, A => do
    tick
    let n ← lenL b.qs
    let D ← dropL (n / 2) b.qs
    match D, A with
    | [], A => do
      let R ← roundTurnT B A
      return .done [] :: R
    | _ :: D', a :: A' => do
      let C ← takeL (n / 2) b.qs
      let R ← roundTurnT B A'
      return .split ⟨C, b.l, a.2⟩ ⟨D', a.2, b.r⟩ a :: R
    | _ :: _, [] => return []

/-- One depth of the list. -/
def solveRoundT (L : Fixed) (QA QC : Screen) (B : List Batch) : Steps (List (Turn Batch (List (ℤ × ℤ)) (ℤ × ℤ))) := do
  let M ← midsT B
  let A ← bidsT L QA QC M
  roundTurnT B A

/-- The answers of the halves and the middle answer. -/
def solveGlue (a : ℤ × ℤ) (x y : List (ℤ × ℤ)) : Steps (List (ℤ × ℤ)) := appendL x (a :: y)

/-- All pairs of the list; every pair has an eligible pivot. -/
def solveT (L : Fixed) (QA QC : Screen) (qs : List Bid) : Steps (List (ℤ × ℤ)) := do
  let n ← lenL qs
  let r ← batchT (solveRoundT L QA QC) solveGlue (Nat.log 2 n + 2) [⟨qs, L.p₀, L.p₁⟩]
  return r.headD []

/-! ### One layer -/

/-- Puts the answers back: `none` for a pair without an eligible pivot. -/
def backT : List Bid → List (ℤ × ℤ) → Steps (List (Option (ℤ × ℤ)))
  | [], _ => do tick; return []
  | a :: K, A => do
    tick
    if a.l ≤ a.r then
      match A with
      | [] => return []
      | o :: A' => do
        let R ← backT K A'
        return some o :: R
    else do
      let R ← backT K A
      return none :: R

/-- **T3, one layer**: for an ordered list of pairs `(x, j)` the maximum of `A_s(x, p) + C_s(p, j)` over the eligible pivots with its first place, from the solver of the endpoint `v` and the screens of the two leg differences between `v` and `s`. -/
def atT (L : Fixed) (QA QC : Screen) (xs : List (ℤ × ℤ)) : Steps (List (Option (ℤ × ℤ))) := do
  let K ← traverseL (fun q : ℤ × ℤ => do
    let l ← L.lo q.1
    let r ← L.hi q.2
    return (⟨q.1, q.2, l, r⟩ : Bid)) xs
  let E ← filterL (fun a : Bid => decide (a.l ≤ a.r)) K
  let A ← solveT L QA QC E
  backT K A

end RangeLIS.Curve
