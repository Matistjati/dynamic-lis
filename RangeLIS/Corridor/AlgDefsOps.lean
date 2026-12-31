module

public import RangeLIS.Corridor.AlgDefsAnswer

/-!
# The algorithm, counted (6): the procedures of every height

-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

variable {C B : Type}

/-- The four procedures of a level from its three steps and its screening. -/
def opsOf (V : Lvl C) (scr : Block C → Bool → List Box → Steps (List (Option ℤ))) (n : ℕ) : Ops (Block C) where
  join b rev x y lo hi := do tick; splitBest (b.selD rev) x y lo hi
  screen := scr
  points := pointsWith V scr
  profiles := profilesWith V scr n

def lvlLeaf (n : ℕ) : Lvl LeafBody where
  sweep := leafSweep n
  old := leafOld
  certs := leafCerts

def lvlNode (O : Ops B) (n : ℕ) : Lvl (List B) where
  sweep := nodeSweep O n
  old := nodeOld O n
  certs := nodeCerts O

/-- The procedures of a leaf on the grid `0, …, n`. -/
def opsLeaf (n : ℕ) : Ops Leaf := opsOf (lvlLeaf n) leafScreen n

/-- The procedures of a node from those of its children. -/
def opsNode (n : ℕ) (O : Ops B) : Ops (Node B) := opsOf (lvlNode O n) (nodeScreen (lvlNode O n)) n

/-- The procedures of the blocks of height `j`. -/
def ops (n : ℕ) : (j : ℕ) → Ops (Blk j)
  | 0 => opsLeaf n
  | j + 1 => opsNode n (ops n j)

end RangeLIS.Corridor.Alg
