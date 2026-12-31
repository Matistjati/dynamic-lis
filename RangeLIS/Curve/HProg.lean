import RangeLIS.Curve.HReads

/-!
# Letter H: the procedure, part 1: working on one optimizer (H3 and H5)

**Paper:** `thm:ordered-maxima`, `lem:peak`, `lem:potential`.

* `suppress`: "subtract one on each exterior tail until this is true" (H5).
* `slide`: "list the monotone difference by direct bisections … a scalar and unit suffix shifts" (H5; H3 on the monotone pieces).
* `handover`: the change of the name (4).
* `trial`, `offer`: one trial (2): `ξ = max(θ, m-λ)` on `P`, `m-λ` elsewhere.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High
open RangeLIS.Steps

variable {ι σ : Type} (E : Reads ι σ) (bx : ι → LayerBox)

/-- "test the least winner at the first terminal and greatest at the last … Subtract one on each exterior tail until this is true": afterwards all winners at the terminals `[u, v]` are in `[lo, hi]`.  The first number is only a limit for the recursion. -/
def suppress (c : ι) (lo hi u v : ℤ) : ℕ → σ → Steps σ
  | 0, s => do tick; return s
  | n + 1, s => do
    tick
    let x ← (E.old c).ask s u
    let y ← (E.old c).ask s v
    if lo ≤ x.2.1 ∧ y.2.2 ≤ hi then return s else do
      let s ← (E.old c).shift s false (bx c).p0 (lo - 1)
      let s ← (E.old c).shift s false (hi + 1) (bx c).p1
      suppress c lo hi u v n s

/-- `n` unit suffix shifts at `p`. -/
def bump (c : ι) (p : ℤ) (up : Bool) : ℕ → σ → Steps σ
  | 0, s => do tick; return s
  | n + 1, s => do
    tick
    let s ← (E.old c).shift s up p (bx c).p1
    bump c p up n s

/-- A jump by `δ` at `p`: `|δ|` unit suffix shifts. -/
def jump (c : ι) (p δ : ℤ) (s : σ) : Steps σ := bump E bx c p (0 ≤ δ) δ.natAbs s

/-- For a function `h` that is monotone on `[lo, hi]`, with the values `vlo`, `vhi` at the ends: add `h(p) - h(lo)` on `[lo, hi]`, nothing before, and `h(hi) - h(lo)` behind.  An interval with equal ends is not divided. -/
def slide (c : ι) (h : ℤ → Steps ℤ) : ℕ → (lo hi vlo vhi : ℤ) → σ → Steps σ
  | 0, _, _, _, _, s => do tick; return s
  | n + 1, lo, hi, vlo, vhi, s => do
    tick
    if vlo = vhi then return s
    else if hi ≤ lo + 1 then jump E bx c hi (vhi - vlo) s
    else do
      let mid := (lo + hi) / 2
      let vm ← h mid
      let s ← slide c h n lo mid vlo vm s
      slide c h n mid hi vm vhi s

/-- **Change of the name** from `k` to `i` on `[lo, hi]`: add the monotone difference `W_i - W_k`, "extend it constantly at both ends".  The pair is a version and its known scalar. -/
def handover (L : ℕ) (c : ι) (i k lo hi : ℤ) (s : σ × ℤ) : Steps (σ × ℤ) := do
  let h := fun p => do return (← E.W c i p) - (← E.W c k p)
  let v0 ← h lo
  let v1 ← h hi
  let t ← slide E bx c h (L + 1) lo hi v0 v1 s.1
  return (t, s.2 + v0)

/-- The least `p ∈ [lo, hi)` with `q p`, or `hi`, for a test that stays true once it is true. -/
def seek (q : ℤ → Steps Bool) : ℕ → (lo hi : ℤ) → Steps ℤ
  | 0, lo, _ => do tick; return lo
  | n + 1, lo, hi => do
    tick
    if hi ≤ lo then return lo else do
      let mid := (lo + hi) / 2
      if ← q mid then seek q n lo mid else seek q n (mid + 1) hi

/-- What a trial starts from: the box, the name `k` of the working optimizer, its version and its scalar. -/
structure Job (ι σ : Type) where
  ask : Ask ι
  k : ℤ
  s : σ
  off : ℤ

/-- A trial: the job, the pieces `(u, v, y)` of `P` on which `θ = (R_i - W_k) + y` is monotone, `m = max θ`, and `λ`. -/
structure Trial (ι σ : Type) extends Job ι σ where
  cuts : List (Piece)
  m : ℤ
  lam : ℕ

/-- `θ(p)` for the known part `y`. -/
def theta (J : Job ι σ) (y p : ℤ) : Steps ℤ := do return (← E.R J.ask.c J.ask.i J.ask.s0 J.ask.s1 p) - (← E.W J.ask.c J.k p) + y

/-- The pieces: the runs of `Y`, cut at the division `μ` of `R_i - W_k`. -/
def cutAt (μ : ℤ) : List Piece → Steps (List Piece)
  | [] => do tick; return []
  | (u, v, y) :: rs => do
    tick
    let r ← cutAt μ rs
    if u < μ ∧ μ ≤ v then return (u, μ - 1, y) :: (μ, v, y) :: r else return (u, v, y) :: r

/-- "Find `m` by testing run ends." -/
def topEnd (J : Job ι σ) : List (Piece) → Steps (Option ℤ)
  | [] => do tick; return none
  | (u, v, y) :: r => do
    tick
    let a ← theta E J y u
    let z ← theta E J y v
    let m ← topEnd J r
    return some (m.elim (max a z) (max (max a z)))

/-- **Preparing the trials of one block**: "Locate the division by bisection": for `i ≤ k` the first pivot where the winning site of `W_k` is at least `s0`, for `k < i` where it is greater than `s1`. -/
def trial (L : ℕ) (J : Job ι σ) (rs : List Piece) : Steps (Trial ι σ) := do
  let μ ← seek (fun p => do let x ← E.site J.ask.c J.k p; return if J.ask.i ≤ J.k then J.ask.s0 ≤ x else J.ask.s1 < x) L J.ask.lo (J.ask.hi + 1)
  let cuts ← cutAt μ rs
  let m ← topEnd E J cuts
  return { J with cuts := cuts, m := m.getD 0, lam := 1 }

/-- `max(θ(p), m-λ)` -/
def clip (T : Trial ι σ) (y p : ℤ) : Steps ℤ := do return max (← theta E T.toJob y p) (T.m - T.lam)

/-- Adding `ξ - (m-λ)` to the working optimizer, piece by piece; `cur` is the value of `ξ` before the piece. -/
def lift (L : ℕ) (T : Trial ι σ) : List (Piece) → (cur : ℤ) → σ → Steps σ
  | [], cur, s => do tick; jump E bx T.ask.c (T.ask.hi + 1) (T.m - T.lam - cur) s
  | (u, v, y) :: r, cur, s => do
    tick
    let a ← clip E T y u
    let z ← clip E T y v
    let s ← jump E bx T.ask.c u (a - cur) s
    let s ← slide E bx T.ask.c (clip E T y) (L + 1) u v a z s
    lift L T r z s

/-- The test at the winner `p`: `p ∈ P` and `ξ(p) = θ(p)`. -/
def passes (T : Trial ι σ) (p : ℤ) : List (Piece) → Steps Bool
  | [] => do tick; return false
  | (u, v, y) :: r => do
    tick
    if u ≤ p ∧ p ≤ v then return T.m - T.lam ≤ (← theta E T.toJob y p) else passes T p r

/-- An offer: the trial, its value, the winning pivot, and if it is accepted. -/
structure Offer (ι σ : Type) where
  T : Trial ι σ
  val : ℤ
  p : ℤ
  pass : Bool

/-- **One trial** (2): "Read the unrestricted optimum on `C⁰`, using its first pivot.  If the pivot lies in `F` and `ξ = θ` there, the offer is the actual restricted score … Otherwise … the offer is provisional." `j`: the terminal. -/
def offer (L : ℕ) (j : ℤ) (T : Trial ι σ) : Steps (Offer ι σ) := do
  let s ← lift E bx L T T.cuts (T.m - T.lam) T.s
  let o ← (E.old T.ask.c).ask s j
  let ok ← passes E T o.2.1 T.cuts
  return ⟨T, o.1 + T.off + (T.m - T.lam), o.2.1, ok⟩

end RangeLIS.Curve.High
