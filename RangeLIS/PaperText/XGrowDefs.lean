import RangeLIS.PaperText.XGapDefs

/-!
# Lists of any length, by building again (definitions only)

"Let `ℓ = max(n, m)` for the `m` at the start.  We build the structure for at most `2ℓ` places.  After `⌊ℓ/2⌋ + 1` insertions and deletions we forget everything but the list and build anew, with the `ℓ` of this moment.  …  Every build draws new random bits."

`growV W bits n`: `W ℓ` is the structure for arrays of cells below the array with gaps for `2ℓ` places, and `bits ℓ` computes how many random bits it reads.  The random bits are one long list; each build takes the next ones.  A list has no greatest length now: `freeW`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap

/-- The list after an operation, without a greatest length. -/
def Edit.free (xs : Arr) : Edit → Arr
  | .ins i c => xs.insertIdx i c
  | .del i => xs.eraseIdx i
  | .set i c => xs.set i c

/-- A list of places of any length. -/
def freeW : World Arr Edit := ⟨Edit.free, rangeLis⟩

/-- The places in the slots, without the gaps. -/
def readL : Arr → Steps Arr
  | [] => do tick; return []
  | none :: a => do tick; readL a
  | some x :: a => do tick; let r ← readL a; return decode x :: r

/-- The list that a layout holds. -/
def listG (G : GapSt) : Steps Arr := do
  tick
  let a ← cellsLay G.s G.lay []
  readL a

variable (W : ℕ → Dyn (List Bool) Arr (ℕ × Option ℤ)) (bits : ℕ → Steps ℕ) (n : ℕ)

/-- The state: `ℓ`, how many insertions and deletions there are until one builds again, the structure of the last build, and the random bits that are left. -/
structure GrowSt where
  size : ℕ
  left : ℕ
  lay : GapSt
  st : (W size).State
  rest : List Bool

/-- **A build** for the list `xs`, with the next random bits of `w`. -/
def buildV (w : List Bool) (xs : Arr) : Steps (GrowSt W) := do
  tick
  let m ← lenL xs
  let b ← bits (max n m)
  let u ← takeL b w
  let v ← dropL b w
  let S ← (gapV (W (max n m)) (2 * max n m)).start u xs
  return ⟨max n m, max n m / 2, S.1, S.2, v⟩

/-- **The structure for lists of any length.** -/
def growV : Dyn (List Bool) Arr Edit where
  State := GrowSt W
  start := buildV W bits n
  edit σ e := do
    tick
    let S ← (gapV (W σ.size) (2 * σ.size)).edit (σ.lay, σ.st) e
    match e.moves, σ.left with
    | false, j => return ⟨σ.size, j, S.1, S.2, σ.rest⟩
    | true, j + 1 => return ⟨σ.size, j, S.1, S.2, σ.rest⟩
    | true, 0 => do
      let xs ← listG S.1
      buildV W bits n σ.rest xs
  ask σ l r := do
    tick
    (gapV (W σ.size) (2 * σ.size)).ask (σ.lay, σ.st) l r

/-- A deterministic structure that is given random bits and does not read them. -/
def quietV {α ε : Type} (V : Dyn Unit α ε) : Dyn (List Bool) α ε := ⟨V.State, fun _ a => V.start () a, V.edit, V.ask⟩

/-- It needs none. -/
def noBits (_ : ℕ) : Steps ℕ := do tick; return 0

/-- The number of random bits of `listTrade` for `m` places: `numBits a a (2 slotN m)`. -/
def bitsT (a m : ℕ) : Steps ℕ := do
  tick
  let q ← slotNums m
  let w ← powS q.2
  let b ← SqrtIndel.digitsS (64 * (2 * (q.1 * w)) + 127)
  return 8 * ((2 * a + a + 12) * b) * b

end RangeLIS.PaperText.XGap
