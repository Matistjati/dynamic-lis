module

public import RangeLIS.CubeOuter.CutGreedy
public import RangeLIS.CubeOuter.Programs
public import RangeLIS.SqrtAlgDefs

/-!
# The cutter: the windows of a strip and their layers (definitions only)

`cutter` takes the points of a strip by position and gives, for every scale `k` with `T 2^k ≤ M`, the greedy windows with cap `400 T 2^k`, and for
each window its points by position, its distinct values, and one sampled layer for each repetition. Steps: a polylogarithm times `(R+1)(M+1)`.

1. Sort the points once by key, that is by `(value, −position)`: chains are then the lists with increasing positions.
2. `tops`: one patience pass from the top gives, for every key, the longest chain among the keys from there on. The greedy cut needs it: a chunk is
   closed at the first value where its height reaches the cap, *if the height up to the top is larger*. Reading on until that is known is too slow.
3. For each scale, `cuts`: one patience pass from the bottom. When a chunk is started its height up to the top is looked up; if it is at most the
   cap, there are no more cuts. Otherwise the chunk is closed where its tails reach the cap, and further keys with this value are skipped.
4. `parts`: the keys of a window are consecutive. Each key is read at most four times, since a window has two chunks.
5. `room`: sort the keys of the window back by position, one patience pass for the ranks, sort by key; then one pass for each repetition.

The tape is read by `row` only, one step for a number. `κ` is 400 in the algorithm, and smaller in the tests (`Tests/CubeCut.lean`), which would
otherwise never see two chunks.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps RangeLIS.SqrtAlg

namespace O2

/-- One patience step: `z` takes the place of the least tail `≥ z`. -/
def push (z : ℤ) (t : Ordnode ℤ) : Steps (Ordnode ℤ) := do
  tick
  let q ← succS z t ⊤
  match q with
  | ⊤ => insertS z t
  | (s : ℤ) =>
    let t' ← eraseS s t
    insertS z t'

/-- The order of the keys: by value, then from right to left. -/
def byKey (p q : Point) : Bool := decide (p.2 < q.2 ∨ p.2 = q.2 ∧ q.1 ≤ p.1)

def byPos (p q : Point) : Bool := decide (p.1 ≤ q.1)

def byKeyR (p q : Point × ℕ) : Bool := byKey p.1 q.1

/-- Each key with the length of the longest chain among the keys from there on. The tree holds the tails, with positions negated. -/
def tops : List Point → Steps (List (Point × ℕ) × Ordnode ℤ)
  | [] => do tick; return ([], .nil)
  | p :: ks => do
    tick
    let r ← tops ks
    let t ← push (-p.1) r.2
    return ((p, Ordnode.size t) :: r.1, t)

def isCut (d : Option ℤ) (y : ℤ) : Bool :=
  match d with
  | none => false
  | some e => decide (e = y)

/-- The greedy cuts. `t`: the tails of the current chunk (empty if it has not started), `d`: the last cut. -/
def cuts (cap : ℕ) : Ordnode ℤ → Option ℤ → List (Point × ℕ) → Steps (List ℤ)
  | _, _, [] => do tick; return []
  | t, d, (p, h) :: ks => do
    tick
    if isCut d p.2 then cuts cap t d ks
    else if Ordnode.size t = 0 ∧ h ≤ cap then return []
    else
      let t' ← push p.1 t
      if cap ≤ Ordnode.size t' then
        let es ← cuts cap .nil (some p.2) ks
        return p.2 :: es
      else cuts cap t' d ks

/-- The keys with values `≤ c`, and the rest. -/
def span (c : ℤ) : List Point → Steps (List Point × List Point)
  | [] => do tick; return ([], [])
  | p :: ks => do
    tick
    if p.2 ≤ c then
      let r ← span c ks
      return (p :: r.1, r.2)
    else return ([], p :: ks)

/-- The windows with their keys. `ks` are the keys above `a`. -/
def parts (a : Option ℤ) : List ℤ → List Point → Steps (List ((Option ℤ × Option ℤ) × List Point))
  | [], ks => do tick; return [((a, none), ks)]
  | [_], ks => do tick; return [((a, none), ks)]
  | c :: d :: es, ks => do
    tick
    let e ← span d ks
    let s ← span c ks
    let r ← parts (some c) (d :: es) s.2
    return ((a, some d), e.1) :: r

/-- The distinct values of sorted keys. -/
def distinct : List Point → Steps (List ℤ)
  | [] => do tick; return []
  | p :: ks => do
    tick
    let r ← distinct ks
    match r with
    | [] => return [p.2]
    | y :: ys => if y = p.2 then return y :: ys else return p.2 :: y :: ys

/-- Each point, by position, with its rank. `t`: the tails of the points before. -/
def ranks : Ordnode ℤ → List Point → Steps (List (Point × ℕ))
  | _, [] => do tick; return []
  | t, p :: ps => do
    tick
    let q ← rankS (p.2 - 1) t
    let t' ← push p.2 t
    let r ← ranks t' ps
    return (p, q + 1) :: r

/-- The points of rank `x`, or nothing if there are too many. -/
def oneLayer (ℓ c m : ℕ) (rs : List (Point × ℕ)) (x : ℕ) : Steps (List Point) := do
  let L ← filterL (fun p => decide (p.2 = x)) rs
  let n ← lenL L
  if n * ℓ ≤ c * m then mapL (fun p => p.1) L else return []

/-- One window. `xs`: the sampled ranks of its scale. -/
def room (ℓ c k : ℕ) (xs : List ℕ) (u : (Option ℤ × Option ℤ) × List Point) : Steps WinData := do
  let m ← lenL u.2
  let pts ← ofPair (msort byPos m u.2)
  let vals ← distinct u.2
  let rs ← ranks .nil pts
  let rk ← ofPair (msort byKeyR m rs)
  let ls ← traverseL (oneLayer ℓ c m rk) xs
  return ⟨⟨u.1.1, u.1.2, k⟩, pts, vals, ls⟩

variable {M R : ℕ}

/-- The last `j` numbers of a row of the tape. -/
def row (ω : Tape (Shared.Scale M) R) (k : Shared.Scale M) : (j : ℕ) → j ≤ R → Steps (List ℕ)
  | 0, _ => do tick; return []
  | j + 1, h => do
    tick
    let r ← row ω k j (Nat.le_of_succ_le h)
    return ω k ⟨R - (j + 1), by omega⟩ :: r

/-- `p` is the power of two of the scale `k`. -/
def IsPow (k p : ℕ) : Prop := p = 2 ^ k

theorem isPow_zero : IsPow 0 1 := rfl

theorem isPow_succ {k p : ℕ} (e : IsPow k p) : IsPow (k + 1) (2 * p) := by
  unfold IsPow at *; rw [e, pow_succ, Nat.mul_comm]

theorem scale_lt {T k p : ℕ} (e : IsPow k p) (h : 0 < T ∧ T * p ≤ M) : k < Nat.log 2 M + 1 := by
  subst e
  exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) ((Nat.le_mul_of_pos_left _ h.1).trans h.2))

/-- The row of the tape for the scale `k`. (The logarithm is in the type of the index only; nothing computes it.) -/
def scaleOf {T k p : ℕ} (e : IsPow k p) (h : 0 < T ∧ T * p ≤ M) : Shared.Scale M := ⟨k, scale_lt e h⟩

/-- The windows of the scales `k, k + 1, …`. -/
def loop (κ T c : ℕ) (ω : Tape (Shared.Scale M) R) (ks : List Point) (hs : List (Point × ℕ)) :
    ℕ → (k p : ℕ) → IsPow k p → Steps (List WinData)
  | 0, _, _, _ => do tick; return []
  | n + 1, k, p, e => do
    tick
    if h : 0 < T ∧ T * p ≤ M then
      let es ← cuts (κ * (T * p)) .nil none hs
      let us ← parts none es ks
      let xs ← row ω (scaleOf e h) R (Nat.le_refl R)
      let ws ← traverseL (room (T * p) c k xs) us
      let r ← loop κ T c ω ks hs n (k + 1) (2 * p) (isPow_succ e)
      appendL ws r
    else return []

def cutterWith (κ : ℕ) : Cutter M R := fun T c ω S => do
  let m ← lenL S
  let ks ← ofPair (msort byKey m S)
  let hs ← tops ks
  loop κ T c ω ks hs.1 (M + 1) 0 1 isPow_zero

end O2

/-- **The cutter.** -/
def cutter {M R : ℕ} : Cutter M R := O2.cutterWith 400

end DynLIS.CubeOuter
