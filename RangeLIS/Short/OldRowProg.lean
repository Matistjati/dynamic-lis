import RangeLIS.Curve.HProg

/-!
# Old rows (lem:old-row), part 4: the program

**Paper (short proof):** `lem:old-row`.

| Text | Lean |
|---|---|
| "a live maximum of lem:live for each `F°_i`" | `Old.live i`, `Old.start i`; `Old.F`, `Old.S` read `F°_i(s)`, `σ°(s,z)` |
| "together with `D_j` on `I_j` by `ν_j` runs" | `Req.runs` |
| "we add to the weights the function that is `D_j` on `I_j`, is continued beyond the two ends … and is lowered by `λ` outside" | `addD` |
| "`max{E_j(s), E_j(s_a)-λ}` for `s ∈ P`, continued … we list its steps by binary searches" | `addE` |
| the trials for `λ = 1, 2, 4, …` in case 1 and in case 2 | `tryNear`, `tryFar` |
| *Entering case 2* | `enter` |
| *Handing over* | `hand` |
| "We solve the middle request of the list first and go on with the two halves" | `solve` |

The text goes depth by depth.  Here the two halves are solved one after the other; nothing in the proof uses the order, because no read is made for a whole depth.  `L` is only a limit for the recursions (binary searches, doubling, depth).  A version "up to a stored number": the number is never needed, because the value `K_j(s_j)` is read at the end from `F°`, `σ°` and the runs.
-/

set_option autoImplicit false

namespace RangeLIS.Short.OldRow

open RangeLIS.Steps
open RangeLIS.Curve (Solver Piece repeatT jumpsT headV cutLowT cutHighT)

/-- The old state: a live maximum for each input `i`, its first version, and the numbers `F°_i(s)` and `σ°(s,z)`. -/
structure Old (τ : Type) where
  live : ℤ → Solver τ
  start : ℤ → Steps τ
  F : (i s : ℤ) → Steps ℤ
  S : (s z : ℤ) → Steps ℤ

/-- A request `(i, z)` with the interval `I = [lo, hi]` and the runs of `D` on it. -/
structure Req where
  (i z lo hi : ℤ)
  runs : List Piece

/-- A solved request: its input and column, the new and the old best row. -/
structure Sep where
  (i z s q : ℤ)

/-- Case 2: the direction, the one row `(i, z)` that is used for the whole block, and the version with (eq:guard). -/
structure Kept (τ : Type) where
  fwd : Bool
  (i z : ℤ)
  ver : τ

variable {τ : Type} (E : Old τ) (r0 r1 c0 c1 : ℤ)

/-- A solver as the only layer of the reads of `HProg`, whose `slide` we use.  The other reads are never called. -/
def lone (O : Solver τ) (s : τ) : Curve.High.Reads Unit τ where
  old _ := O
  start _ _ := return s
  W _ _ _ := return 0
  site _ _ _ := return 0
  R _ _ _ _ _ := return 0
  runs _ := return []
  sites _ := return []
  other _ := return []

/-- The rows and columns, as the box of a layer. -/
def oneBox : Unit → Curve.High.LayerBox := fun _ => ⟨r0, r1, c0, c1, r0, r1, 0, 0⟩

/-- `F°_i(s) + σ°(s,z)`, read directly. -/
def Old.at (i z s : ℤ) : Steps ℤ := do return (← E.F i s) + (← E.S s z)

/-- "The function that is `D_j` on `I_j`, continued beyond the two ends … with the values at these ends, and lowered by `λ` outside of `I_j`", up to a constant.  `P`: the runs of `D_j` on `I_j = [lo, hi]`. -/
def addD (O : Solver τ) (lo hi : ℤ) (P : List Piece) (lam : ℕ) (s : τ) : Steps τ := do
  let s ← repeatT O false r0 (lo - 1) lam s
  let s ← repeatT O false (hi + 1) r1 lam s
  jumpsT O r1 false s (headV P) P

/-- `max{E(x), e - λ}` with `E(x) = F°_i(x) + σ°(x,z) - H(x)` for the row `H = F°_k + σ°(·,y)`. -/
def cap (i z k y : ℤ) (e : ℤ) (lam : ℕ) (x : ℤ) : Steps ℤ := do
  return max ((← E.at i z x) - (← E.at k y x)) (e - lam)

/-- `max{E, e - λ}` "for `x ∈ P = [p0, p1]`, continued with the values at the ends of `P`": "we list its steps by binary searches". -/
def addE (L : ℕ) (i z k y : ℤ) (e : ℤ) (lam : ℕ) (p0 p1 : ℤ) (s : τ) : Steps τ := do
  let v0 ← cap E i z k y e lam p0
  let v1 ← cap E i z k y e lam p1
  Curve.High.slide (lone (E.live k) s) (oneBox r0 r1 c0 c1) () (cap E i z k y e lam) (L + 1) p0 p1 v0 v1 s

/-- **Case 1**: "For `λ = 1, 2, 4, …` we make a trial … Then we read the least best row `x` at the column `z_j`.  If `x ∈ I_j`, it is `s_j`."  The first number limits the recursion. -/
def tryNear (i z lo hi : ℤ) (P : List Piece) (s : τ) : ℕ → ℕ → Steps ℤ
  | 0, _ => do tick; return lo
  | n + 1, lam => do
    tick
    let t ← addD r0 r1 (E.live i) lo hi P lam s
    let x ← (E.live i).ask t z
    if lo ≤ x.2.1 ∧ x.2.1 ≤ hi then return x.2.1 else tryNear i z lo hi P s n (2 * lam)

/-- **Case 2**: "The trial is accepted if `x ∈ I_j` and `E_j(x) ≥ E_j(s_a) - λ`."  `e = E_j(s_a)`, `[p0, p1] = P`. -/
def tryFar (L : ℕ) (k : Kept τ) (i z lo hi e p0 p1 : ℤ) (P : List Piece) : ℕ → ℕ → Steps ℤ
  | 0, _ => do tick; return lo
  | n + 1, lam => do
    tick
    let t ← addD r0 r1 (E.live k.i) lo hi P lam k.ver
    let t ← addE E r0 r1 c0 c1 L i z k.i k.z e lam p0 p1 t
    let x ← (E.live k.i).ask t k.z
    let v ← E.at i z x.2.1
    let w ← E.at k.i k.z x.2.1
    if (lo ≤ x.2.1 ∧ x.2.1 ≤ hi) ∧ e - lam ≤ v - w then return x.2.1 else tryFar L k i z lo hi e p0 p1 P n (2 * lam)

/-- *Entering case 2* with the row of the solved request `B`: "We lower the rows before `s_l` in `H = H_r` by `1 + H(q_r) - H(s_l)` and those behind `s_r` by `1 + H(q_r) - H(s_r)`." -/
def enterAt (f : Bool) (B : Sep) (p0 p1 : ℤ) : Steps (Kept τ) := do
  let m ← E.at B.i B.z B.q
  let h0 ← E.at B.i B.z p0
  let h1 ← E.at B.i B.z p1
  let s ← E.start B.i
  let s ← repeatT (E.live B.i) false r0 (p0 - 1) (1 + m - h0).toNat s
  let s ← repeatT (E.live B.i) false (p1 + 1) r1 (1 + m - h1).toNat s
  return ⟨f, B.i, B.z, s⟩

/-- A new block below a block in case 1: "`P = [s_l, s_r]` and `Q = [q_l, q_r]` meet", or `q_r < s_l`, or `s_r < q_l`. -/
def enter : Option Sep → Option Sep → Steps (Option (Kept τ))
  | some l, some r =>
    if r.q < l.s then do return some (← enterAt E r0 r1 true r l.s r.s)
    else if r.s < l.q then do return some (← enterAt E r0 r1 false l l.s r.s)
    else return none
  | _, _ => return none

/-- *Handing over*, for the two halves: the rows above `s` and the rows below `s` are lowered by `1 + max_P H - H(s)`.  A best row of the version at its column is a place of `max_P H`, by (eq:guard). -/
def hand (k : Kept τ) (s : ℤ) : Steps (Kept τ × Kept τ) := do
  let x ← (E.live k.i).ask k.ver k.z
  let m ← E.at k.i k.z x.2.1
  let h ← E.at k.i k.z s
  let u ← repeatT (E.live k.i) false (s + 1) r1 (1 + m - h).toNat k.ver
  let v ← repeatT (E.live k.i) false r0 (s - 1) (1 + m - h).toNat k.ver
  return ({ k with ver := u }, { k with ver := v })

/-- The two halves of the block after its middle request `m` is solved. -/
def halves2 (l r : Option Sep) (m : Sep) : Option (Kept τ) → Steps (Option (Kept τ) × Option (Kept τ))
  | none => do return (← enter E r0 r1 l (some m), ← enter E r0 r1 (some m) r)
  | some k => do
    let h ← hand E r0 r1 k m.s
    return (some h.1, some h.2)

/-- The least best row of `K_j` for the middle request; `[lo, hi]` and `P`: `I_j ∩ [s_a, s_b]` with its runs. -/
def middle (L : ℕ) (R : Req) (p0 p1 lo hi : ℤ) (P : List Piece) : Option (Kept τ) → Steps ℤ
  | none => do tryNear E r0 r1 R.i R.z lo hi P (← E.start R.i) L 1
  | some k => do
    let o := if k.fwd then p0 else p1
    let u ← E.at R.i R.z o
    let v ← E.at k.i k.z o
    tryFar E r0 r1 c0 c1 L k R.i R.z lo hi (u - v) p0 p1 P L 1

/-- One request: `(s_j, K_j(s_j))` and its separator. -/
def one (L : ℕ) (R : Req) (p0 p1 : ℤ) (k : Option (Kept τ)) : Steps (Sep × ℤ × ℤ) := do
  let lo := max R.lo p0
  let hi := min R.hi p1
  let P ← cutLowT hi R.runs
  let P ← cutHighT lo P
  let s ← middle E r0 r1 c0 c1 L R p0 p1 lo hi P k
  let q ← (E.live R.i).ask (← E.start R.i) R.z
  let v ← E.at R.i R.z s
  let D ← cutHighT s P
  return (⟨R.i, R.z, s, q.2.1⟩, s, v + headV D)

/-- **The halving**: the requests at the places strictly between `a` and `b`; `l`, `r`: the solved neighbours.  The answers are put before `acc`. -/
def solve (L : ℕ) (A : Array Req) : ℕ → (a b : ℕ) → (l r : Option Sep) → Option (Kept τ) → List (ℤ × ℤ) → Steps (List (ℤ × ℤ))
  | 0, _, _, _, _, _, acc => do tick; return acc
  | d + 1, a, b, l, r, k, acc => do
    tick
    if b ≤ a + 1 then return acc else do
      let m := (a + b) / 2
      let x ← one E r0 r1 c0 c1 L (A.getD (m - 1) ⟨0, 0, 0, 0, []⟩) (l.elim r0 Sep.s) (r.elim r1 Sep.s) k
      let c ← halves2 E r0 r1 l r x.1 k
      let acc ← solve L A d m b (some x.1) r c.2 acc
      solve L A d a m l (some x.1) c.1 (x.2 :: acc)

/-- **lem:old-row**: for each request the pair of the least best row `s_j` of `K_j` and the maximum `K_j(s_j)`. -/
def oldRows (L : ℕ) (rs : List Req) : Steps (List (ℤ × ℤ)) := do
  let A ← toArrayL rs
  solve E r0 r1 c0 c1 L A L 0 (A.size + 1) none none none []

end RangeLIS.Short.OldRow
