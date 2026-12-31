module

public import RangeLIS.KernelProductBridgeSorted
public import RangeLIS.StaticSort

/-!
# Theorem Z's product entries from a counted index: definitions only

Trusted surface. Replaces the quoted unit-Monge product of Theorem U
(GGK25 Theorems 1.1, 1.2) by an executable index in SO's unit of cost (`StaticDefs.lean`):

* `pBuild Ls Ds`: from the two input lists of one side of one node (`Ls` the `λ` of the
  reported columns `r_1 < … < r_q`, `Ds` the `D_1, …, D_q` of the sequential LOCATE, both
  zero-based), label both (`KP.label`), sort both views with the counted `msort`, multiply them
  with the counted `ant`, store the product's row view in a counted merge-sort tree (`mtBuild`;
  a row with partner `some c` is stored with value `c + 1`, a row without partner with `0`),
  and store `Ds` sorted (counted `msort`) as an array.
* `pQuery I a b`: the entry `max_{0 ≤ j ≤ q} Σ_{i < j} ([D_i ≤ b] − [L_i > a])` as
  `#{i : D_i ≤ b}` (one binary search on the sorted `Ds`) minus the product's lower-left
  dominance sum at `((a+1)(q+1), (b+1)(q+1))` (two `mtQuery` counts).

**Charges** (SO's convention: a charge `c * m` pays for passes reading at most `c * m` cells).
`pBuild` charges `8 q + 1` for its own passes: `Ls.length` (q), `zipIdx` and `map` of both raw
views (4 q), the map of the product's row view into tree points (q; that view has q entries by
`ant_correct`), `List.toArray` of the sorted `Ds` (q), the length of the points (q), and `O(1)`.
The calls it makes (three `msort`, one `ant`, one `mtBuild`) carry their own counts. `pQuery`
charges `1` for its `O(1)` work plus the counts of its two `mtQuery` and one `bsearch`; the
array `size` and `getD` are `O(1)` as in `mtQuery`. Arithmetic is free, as in SO.

Not charged here (they belong to the node procedure and are counted by `nodeCost`): producing
the input lists, i.e. the reported columns and their stored `λ`, and the `D_j` by LOCATE.
-/

@[expose] public section

namespace RangeLIS
namespace KP

/-- The raw zero-based labelled view of a list, with `q` the group size of the labels. -/
def rawL (q : ℕ) (vs : List ℕ) : View :=
  (vs.zipIdx).map (fun x => (label q x.1 x.2, some x.2))

/-- Order of views by their outer label, as a Boolean. -/
def fstLe (x y : ℕ × Option ℕ) : Bool := decide (x.1 ≤ y.1)

/-- A tree point for one entry of the product's row view: `(row, col + 1)`, or `(row, 0)` for a
row without a point. -/
def treePt (e : ℕ × Option ℕ) : ℕ × ℕ := (e.1, (e.2.map (· + 1)).getD 0)

/-- The index of one side of one node. -/
structure PIdx where
  q : ℕ
  dv : Array ℕ
  tree : MTree

/-- **Build** the index from `Ls` and `Ds` (same length `q`), with the steps. -/
def pBuild (Ls Ds : List ℕ) : PIdx × ℕ :=
  let q := Ls.length
  let d := Nat.log 2 q + 1
  let A := msort fstLe q (rawL q Ls)
  let B := msort fstLe q (rawL q Ds)
  let p := ant d 0 A.1 B.1
  let V := p.1.1.map treePt
  let T := mtBuild V.length V
  let S := msort (fun x y => decide (x ≤ y)) q Ds
  (⟨q, S.1.toArray, T.1.1⟩, A.2 + B.2 + p.2 + T.2 + S.2 + 8 * q + 1)

/-- **Query** the entry at `(a, b)`, with the steps. -/
def pQuery (I : PIdx) (a b : ℕ) : ℤ × ℕ :=
  let i := (a + 1) * (I.q + 1)
  let k := (b + 1) * (I.q + 1)
  let x := mtQuery I.tree (i - 1) 0
  let y := mtQuery I.tree (i - 1) k
  let c := bsearch (fun j => decide (b < I.dv.getD j 0)) 0 I.dv.size
  ((c.1 : ℤ) - ((x.1 - y.1 : ℕ) : ℤ), x.2 + y.2 + c.2 + 1)

end KP

end RangeLIS
