module
/- `scripts/check.sh` runs this file without its first line. It reads proofs, and Lean does not allow that (or `#print axioms`) in a file that
begins with `module`. The line is there because every file of a project for the Palomar registry must have it. -/
public import RangeLIS
public import RangeLIS.Charges.Passes
public import RangeLIS.Charges.Static

/-! The axioms of the final theorems. Expected: `propext`, `Classical.choice`, `Quot.sound` and nothing else. -/

#print axioms RangeLIS.Headline.Corridor
#print axioms RangeLIS.Headline.CorridorWorst
#print axioms RangeLIS.Headline.CubeTime
#print axioms RangeLIS.Headline.CubeTime_coins
#print axioms RangeLIS.Headline.CubeWorst
#print axioms RangeLIS.Headline.CubeWorst_coins
#print axioms RangeLIS.Headline.CubeSpace
#print axioms RangeLIS.Headline.CubeSpace_coins
#print axioms RangeLIS.Corridor.corridor_good
#print axioms RangeLIS.Headline.WholeLower_reduction
#print axioms RangeLIS.Headline.WholeLower
#print axioms RangeLIS.Headline.WholeLowerDet_reduction
#print axioms RangeLIS.Headline.WholeLowerDet
#print axioms RangeLIS.Headline.WholeLowerPaid_reduction
#print axioms RangeLIS.Headline.WholeLowerPaid
#print axioms RangeLIS.Headline.WholeLowerPaidRand_reduction
#print axioms RangeLIS.Headline.WholeLowerPaidRand
#print axioms RangeLIS.Headline.L1_reduction
#print axioms RangeLIS.Headline.L1
#print axioms RangeLIS.Headline.L2_reduction
#print axioms RangeLIS.Headline.L2
#print axioms RangeLIS.Headline.WholeLowerPaidParity_reduction
#print axioms RangeLIS.Headline.WholeLowerPaidParity
#print axioms RangeLIS.Headline.WholeLowerThreshold_reduction
#print axioms RangeLIS.Headline.WholeLowerThreshold
#print axioms RangeLIS.Headline.WholeLowerTapes_reduction
#print axioms RangeLIS.Headline.WholeLowerTapes
#print axioms RangeLIS.Headline.WholeLowerPaidParityTapes_reduction
#print axioms RangeLIS.Headline.WholeLowerPaidParityTapes
#print axioms RangeLIS.Headline.WholeLowerThresholdTapes_reduction
#print axioms RangeLIS.Headline.WholeLowerThresholdTapes
#print axioms RangeLIS.Headline.BelowHalf
#print axioms RangeLIS.Corridor.Worst.stored_small
#print axioms RangeLIS.Corridor.Sizes.stored_poly
#print axioms DynLIS.CubeOuter.Words.stored_valid
#print axioms RangeLIS.BelowHalf.Frame.stored_small
#print axioms RangeLIS.BelowHalf.Frame.limits_size

open Lean Elab Command in
/-- Walks through every declaration of the two libraries and everything that they use, also in Lean and Mathlib, and stops if there is an axiom besides
the three. Nothing in the libraries may be unsafe or evaluated by other code than its definition. -/
elab "#all_axioms" : command => do
  let env ← getEnv
  let mut todo : Array Name := #[]
  for (n, c) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless [`RangeLIS, `DynLIS].contains env.header.moduleNames[i.toNat]!.getRoot do continue
    if c.isUnsafe && !n.isInternalDetail || (Lean.Compiler.getImplementedBy? env n).isSome || isExtern env n then
      throwError "{n} is unsafe, or is evaluated by other code than its definition"
    todo := todo.push n
  let own := todo.size
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.checked.get.find? n | throwError "no declaration {n}"
    if c matches .axiomInfo _ then found := found.insert n
    todo := todo ++ c.type.getUsedConstants
    if let some v := c.value? (allowOpaque := true) then todo := todo ++ v.getUsedConstants
    if let .inductInfo i := c then todo := todo ++ i.ctors.toArray
  for a in found.toList do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "the axiom {a} is used"
  if own < 1000 then throwError "only {own} declarations found"
  logInfo m!"all declarations of RangeLIS and DynLIS, and all that they use: only the axioms {found.toList}"

#all_axioms
