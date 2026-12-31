module

public import RangeLIS.CostModel
public import RangeLIS.InstanceRun
public import RangeLIS.Steps
public import DynLIS.PrefixQueryCorrect

/-!
# A dynamic prefix-LIS structure whose every operation is counted

A part of a larger file of the development: only what the theorems and tests of this project use, `PrefixAlg`, `mk`,
`build`, `St`, `assign`, `ask`.
-/

@[expose] public section

namespace RangeLIS

/-- A dynamic prefix-LIS structure with counted operations. -/
structure PrefixAlg where
  /-- the stored state -/
  St : Type
  /-- preprocessing of an array (absent cells allowed) -/
  build : Arr → Steps St
  /-- the assignment `A[x] := v` (`v = none` empties the cell; no effect outside the array) -/
  assign : St → ℕ → Option ℤ → Steps St
  /-- the length of a longest strictly increasing subsequence of the cells `0, …, r` -/
  ask : St → ℕ → Steps ℕ

end RangeLIS
