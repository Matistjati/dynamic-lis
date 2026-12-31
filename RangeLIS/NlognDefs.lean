module

public import RangeLIS.Renew
public import RangeLIS.SqrtIndelDefs

/-!
# The nodes that are created for the trees of tails (definitions only)

A part of a larger file of the development: only what the theorems and tests of this project use, `Tally`, `toSteps`,
`mk`, `made`, `instMonad`, `plain`, `trees`, `forget`.
-/

@[expose] public section

namespace RangeLIS

open Steps

/-- A value, the number of steps, and the number of nodes created for trees of tails. -/
structure Tally (α : Type) extends Steps α where
  made : ℕ

namespace Tally

variable {α β : Type}

instance : Monad Tally where
  pure a := { toSteps := pure a, made := 0 }
  bind m f := { toSteps := m.toSteps >>= fun a => (f a).toSteps, made := m.made + (f m.val).made }

/-- A computation that creates no node of a tree of tails. -/
def plain (m : Steps α) : Tally α := { toSteps := m, made := 0 }

/-- A computation on trees of tails: four nodes for every step. -/
def trees (m : Steps α) : Tally α := { toSteps := m, made := 4 * m.cost }

/-- Without the count of nodes. -/
def forget (m : Tally α) : Steps α := m.toSteps

end Tally

open Tally

end RangeLIS
