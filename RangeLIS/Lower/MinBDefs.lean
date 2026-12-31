module

public import RangeLIS.Lower.GJDefs

/-!
# the min-weight gadget, size `O(QT·min(Q,T))`

`Q` queries = columns `j`, `T` toggles = rows `i`; `X = 2T+1`, `Y = 3Q+1`, `X0 = QX+T+1`:

| point | x | y | weight |
|---|---|---|---|
| chain `l_{j,i}` | `jX+i+2` | `iY+2Q+j+1` | `3·min(Q−j, i+1)` |
| turn `l'_{j,i}` | `(j+1)X−i` | `iY+2Q−j` | `3·min(Q−j, i+1) + M[j][i]` |
| `a_j` | `jX+1` | `Q−j` | 1 |
| toggle `b_i` | `QX+T−i` | `(i+1)Y` if `v_i`, else value `−1` | 1 |
| `r_{i,j'}` | `X0+j'(T+1)+i+1` | `(i+1)Y+j'+1` | `3·min(j'+1, T−i)` |
| `a'_j` | `X0+(Q−j)(T+1)` | `Ytop+j` | 1 |

A weight-`w` point is `w` cells with values `y·S+k`, `k < w`; an absent toggle is one cell
of value `−1`. Query `j` is the slab from `a_j` to `a'_j`.

**Choices.**
1. *The array is given in position order by explicit concatenation* (as in `GJ.lean`): left
   column `j` is `a_j`, `l_{j,0} … l_{j,T−1}`, `l'_{j,T−1} … l'_{j,0}`; then `b_{T−1} …
   b_0`; then right column `j'` is `r_{0,j'} … r_{T−1,j'}`, then `a'_{Q−1−j'}`. Tested, not
   proved.
2. *`S` is a parameter* with `3·min(Q,T)+1 ≤ S`; the reference construction uses `(max weight) + 1`.
4. Point-assignment model only ("'absent' meaning value −1").
-/

@[expose] public section

namespace RangeLIS.Lower

/-! y-coordinates. -/
def minYa (Q j : ℕ) : ℕ := Q - j
def minYl (Q j i : ℕ) : ℕ := i * (3 * Q + 1) + 2 * Q + j + 1
def minYt (Q j i : ℕ) : ℕ := i * (3 * Q + 1) + 2 * Q - j
def minYb (Q i : ℕ) : ℕ := (i + 1) * (3 * Q + 1)
def minYr (Q i j' : ℕ) : ℕ := (i + 1) * (3 * Q + 1) + j' + 1
/-- y of the `a'` point that closes right column `j'` (it is `a'_{Q−1−j'}`, at `Ytop + Q−1−j'`). -/
def minYa' (Q T j' : ℕ) : ℕ := (T + 1) * (3 * Q + 1) + Q + 5 + (Q - 1 - j')

/-- Left column `j`. -/
def minLeftCol (Q T S : ℕ) (M : ℕ → ℕ → Bool) (j : ℕ) : List ℤ :=
  run S (minYa Q j) 1 ++
  (List.range T).flatMap (fun i => run S (minYl Q j i) (3 * min (Q - j) (i + 1))) ++
  (List.range T).reverse.flatMap
    (fun i => run S (minYt Q j i) (3 * min (Q - j) (i + 1) + (M j i).toNat))

/-- The value of the cell of toggle `i`: `y·S` when present, `−1` when absent. -/
def minTVal (Q S : ℕ) (i : ℕ) (b : Bool) : ℤ := if b then ((minYb Q i * S : ℕ) : ℤ) else -1

/-- The centre: toggles `T−1 … 0`, one cell each. -/
def minMid (Q T S : ℕ) (v : ℕ → Bool) : List ℤ :=
  (List.range T).reverse.map (fun i => minTVal Q S i (v i))

/-- Right column `j'`. -/
def minRightCol (Q T S : ℕ) (j' : ℕ) : List ℤ :=
  (List.range T).flatMap (fun i => run S (minYr Q i j') (3 * min (j' + 1) (T - i))) ++
  run S (minYa' Q T j') 1

/-- All left columns. -/
def minLeft (Q T S : ℕ) (M : ℕ → ℕ → Bool) : List ℤ :=
  (List.range Q).flatMap (minLeftCol Q T S M)

/-- The values of the array in position order. -/
def minVals (Q T S : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) : List ℤ :=
  minLeft Q T S M ++ minMid Q T S v ++ (List.range Q).flatMap (minRightCol Q T S)

/-- The gadget array. -/
def minArr (Q T S : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) : Arr :=
  (minVals Q T S M v).map some

/-- Left end of query `j`: the cell of `a_j`. -/
def minQL (Q T S : ℕ) (M : ℕ → ℕ → Bool) (j : ℕ) : ℕ :=
  ((List.range j).flatMap (minLeftCol Q T S M)).length

/-- Right end of query `j` (inclusive): the cell of `a'_j`, which closes right column `Q−1−j`. -/
def minQR (Q T S : ℕ) (M : ℕ → ℕ → Bool) (j : ℕ) : ℕ :=
  (minLeft Q T S M).length + T +
    ((List.range (Q - j)).flatMap (minRightCol Q T S)).length - 1

/-- The constant of query `j`. -/
def minK (Q T j : ℕ) : ℕ := 2 + 3 * (Q - j) * (T + 1)

/-- Position of the cell of toggle `i`. -/
def minTPos (Q T S : ℕ) (M : ℕ → ℕ → Bool) (i : ℕ) : ℕ :=
  (minLeft Q T S M).length + (T - 1 - i)

end RangeLIS.Lower
