module

public import RangeLIS.BelowHalf.RouteDefs

/-!
# Range LIS with both operations in `Õ(n^(4/9))`: marks on two levels, programs (definitions only)

Contract: `RouteDuoGood.lean`, `RouteDuoPush.lean`, `RouteDuoBuild.lean`. Lists: `RouteDuoList.lean`.

**A duo** is one family (`main`) over the whole width and one more family for each of its pieces (`inner`), over the columns of this piece. The main cuts are the multiples of `d` and every
`h`-th mark, so fewer than `h` marks lie strictly inside of a main piece (`h = R ^ 2` for at most `R ^ 3` marks). These are the sources of the inner family, with cuts at all their columns. All marks are
sources of the main family: a mark inside of a piece enters the next one with the vector that it has there.

* `Duo.build`: `ps` are the marks in the order northwest and `qs` the same backwards, `mk` as for a family. Both levels read the same oracle.
* `Duo.push`: one point. Its inner family first; the changes of the last vectors there are the changes of the marks inside at the end of the main piece (`es` of `Family.push`).
* A query reads the last vectors of `main` only.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS

variable {ρ γ τ ν : Type}

/-! ### Lists -/

/-- After `k` elements every element with the distance `s + 1`. -/
def everyFrom (s : ℕ) : ℕ → List ℤ → Steps (List ℤ)
  | _, [] => do tick; return []
  | 0, x :: xs => do
    tick
    let r ← everyFrom s s xs
    return x :: r
  | k + 1, _ :: xs => do tick; everyFrom s k xs

/-- Every element whose number, from one, is a multiple of `h`. -/
def every (h : ℕ) (xs : List ℤ) : Steps (List ℤ) := everyFrom (h - 1) (h - 1) xs

/-- The part of the marks `qs`, by increasing column, for the piece `(a, b]`; `k` is their number. Returned: the columns strictly inside, with `b` at the end; the marks strictly inside, backwards
before `acc`; the marks from `b` on, and their number. -/
def takeIn (a b : ℤ) : ℕ → List Point → List Point → Steps ((List ℤ × List Point) × ℕ × List Point)
  | k, [], acc => do tick; return (([b], acc), k, [])
  | k, p :: qs, acc => do
    tick
    if p.1 ≤ a then takeIn a b (k - 1) qs acc
    else if p.1 < b then
      let r ← takeIn a b (k - 1) qs (p :: acc)
      return ((p.1 :: r.1.1, r.1.2), r.2)
    else return (([b], acc), k, p :: qs)

/-! ### Two levels -/

structure Duo (ρ γ ν : Type) where
  main : Family ρ γ ν
  inner : List (Family ρ γ ν)

/-- The inner families of the main pieces after the column `a`, for the points `Z` and the marks `qs` after it. In the order northwest, the marks before those of a piece are the ones from `b` on; so
their number is the number of the first mark inside. -/
def inners (K : Kit ρ γ τ ν) (mk : ℕ → Point → ℤ → Steps ρ) (lo hi : ℤ) : ℤ → List ℤ → ℕ → List Point → List Point → Steps (List (Family ρ γ ν))
  | _, [], _, _, _ => do tick; return []
  | a, b :: bs, k, qs, Z => do
    tick
    let p ← upTo b Z
    let J ← takeIn a b k qs []
    let F ← Family.build K (fun i q x => mk (J.2.1 + i) q x) lo hi a J.1.1 J.1.2 p.1
    let r ← inners K mk lo hi b bs J.2.1 J.2.2 p.2
    return F :: r

/-- `d`: the greatest width of a piece; `X`: the last column; every `h`-th mark is at a main cut. -/
def Duo.build (K : Kit ρ γ τ ν) (mk : ℕ → Point → ℤ → Steps ρ) (lo hi d X : ℤ) (h : ℕ) (ps qs Z : List Point) : Steps (Duo ρ γ ν) := do
  let r ← lenL qs
  let xs ← mapL Prod.fst qs
  let ys ← every h xs
  let cuts ← cutsOf d X 0 ys
  let F ← Family.build K mk lo hi 0 cuts ps Z
  let Fs ← inners K mk lo hi 0 cuts r qs Z
  return ⟨F, Fs⟩

/-- The point `z` in the inner family of its main piece. Also the changes of the last vectors of this family. -/
def pushInner (K : Kit ρ γ τ ν) (T : ℕ) (z : Point) (up : Bool) : List (Slab γ) → List (Family ρ γ ν) → Steps (List (Family ρ γ ν) × List Wave)
  | s :: ss, F :: Fs => do
    tick
    if s.b < z.1 then
      let r ← pushInner K T z up ss Fs
      return (F :: r.1, r.2)
    else
      let r ← F.push K T z up []
      return (r.1 :: Fs, r.2)
  | _, _ => do tick; return ([], [])

/-- One edit. -/
def Duo.push (K : Kit ρ γ τ ν) (T : ℕ) (D : Duo ρ γ ν) (z : Point) (up : Bool) : Steps (Duo ρ γ ν) := do
  let r ← pushInner K T z up D.main.slabs D.inner
  let F ← D.main.push K T z up r.2
  return ⟨F.1, r.1⟩

end RangeLIS.BelowHalf.Route
