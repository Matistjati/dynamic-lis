module

public import RangeLIS.BelowHalf.SelDefs

/-!
# Part 4, the shared cold selector: the initial functions of one name (definitions only)

`Seed` computes each of them on demand from the shared tree; a store of `StoreDefs.lean` gets them as its `Cold`. Contract: `Seed.Good` and `ColdGood` in `SelContracts.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Steps
open RangeLIS.BelowHalf.Store (Cold)
open DynLIS.CubeBlock.K3 (first last)

/-! ### The initial functions of one name -/

/-- The name `i` with its sites `lo … hi`, all of which have an argument; `c` is subtracted from its weights. -/
structure Seed where
  i : ℤ
  lo : ℤ
  hi : ℤ
  c : ℤ

namespace Seed

/-- `none` if the name has no site with an argument. -/
def make (S : Src) (B : Frame) (i c : ℤ) : Steps (Option Seed) := do
  let l ← S.low i
  let h ← last B.s0 B.s1 fun z => do
    let t ← S.adm z
    return decide (t ≤ B.x1)
  return if max l B.s0 ≤ h then some ⟨i, max l B.s0, h, c⟩ else none

variable (S : Src) (B : Frame) (T : Tree) (s : Seed)

def weight (z : ℤ) : Steps ℤ := do
  let v ← S.F s.i z
  return v - s.c

/-- The maximum `G(x)` over all sites, and the first and last site that attain it. -/
def ext (x : ℤ) : Steps (ℤ × ℤ × ℤ) := do
  let o ← T.read S B s.i x B.s0 B.s1
  let r := o.getD (0, 0, 0)
  return (r.1 - s.c, r.2)

def top (x : ℤ) : Steps ℤ := do
  let r ← s.ext S B T x
  return r.1

/-- `G(x)` minus the maximum over the sites `l … h` only. -/
def bracket (l h x : ℤ) : Steps ℤ := do
  let u ← T.best S B s.i x B.s0 B.s1
  let v ← T.best S B s.i x l h
  return u.getD 0 - v.getD 0

/-- The least `h(z) - b(z)` over the sites `l … h`, and an argument where it is attained: only the first argument whose first best site is not
before `l`, and the argument before it, are tried. -/
def least (l h : ℤ) : Steps (ℤ × ℤ) := do
  let a ← S.adm l
  let m ← first a B.x1 fun x => do
    let r ← s.ext S B T x
    return decide (l ≤ r.2.1)
  let u ← if m ≤ B.x1 then s.bracket S B T l h m else pure 0
  let v ← if a < m then s.bracket S B T l h (m - 1) else pure 0
  return if m ≤ B.x1 ∧ (m ≤ a ∨ u ≤ v) then (u, m) else (v, m - 1)

/-- The first argument at which `G(x) - M(z, x)` is least. -/
def wit (z : ℤ) : Steps ℤ := do
  let r ← s.least S B T z z
  let w ← s.weight S z
  let a ← S.adm z
  first a r.2 fun x => do
    let u ← s.top S B T x
    let v ← S.M z x
    return decide (u - v ≤ r.1 + w)

/-- The readers for the four stores. -/
def coldB : Cold := .points (s.weight S)
def coldG : Cold := .points (s.top S B T)
def coldU : Cold := .points (s.wit S B T)
def coldGap : Cold := ⟨fun z => do let r ← s.least S B T z z; return r.1, fun l h => do let r ← s.least S B T l h; return r.1⟩

end Seed

end RangeLIS.BelowHalf.Sel
