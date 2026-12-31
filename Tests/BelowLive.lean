module

public import RangeLIS.BelowHalf.LiveUse
public import RangeLIS.BelowHalf.StoreMaskRead
public import Tests.Lib.BelowLiveRuns
public meta import RangeLIS.BelowHalf.LiveUse
public meta import RangeLIS.BelowHalf.StoreMaskRead
public meta import Tests.Lib.BelowLiveRuns

/-!
# Part 5: the event of one maximum, `edit`, against brute force

`Tests/Lib/BelowLiveCases.lean` has the comparison, `Tests/Lib/BelowLiveRuns.lean` the planted errors. Fails if an answer is wrong, if one of the thirteen planted errors is not noticed,
or if one of the cases in `common` did not occur. **Never seen**, also not in a longer run that is not in this project: minima that fall on two separate intervals; one row that passes both complementary
tests; three new witness values. For these there is only the proof.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Dual.Cases

open Steps Store

/-- One name, all sites; every site is a run of its own. -/
def selBase (w : World) (b M : Tab) : Base :=
  let S : Sel.Src := ⟨fun _ z => do tick; return b[z.toNat]!, fun _ => do tick; return 0, reader w M, fun z => do tick; return if 0 ≤ z ∧ z < w.m then w.ad z else 777⟩
  let B : Sel.Frame := ⟨0, 0, 0, w.m - 1, w.n - 1⟩
  let T := (Sel.Tree.build S B (rng 1 (w.m - 1))).val
  match (Sel.Seed.make S B 0 0).val with
  | none => base w b M
  | some s => Dual.base s S B T (w.ad s.lo)

/-- What has to occur, from the truth alone (`events`). -/
def common : List String :=
  ["weight up", "weight down", "matrix up", "matrix down", "no maximum changes", "some maxima change", "all maxima change", "minimum rises", "minimum falls",
  "minimum changes, witness stays", "witness moves right", "witness moves left", "both old extremes miss the gain", "mask with an empty row inside",
  "rises on two intervals"]

#eval show IO Unit from do
  let c ← checkShort 2 2 1 []
  let c ← checkShort 2 3 9 c
  let c ← checkShort 3 2 40 c
  let c ← runMany edit 6 6 30 5 base c
  report c common
  IO.println "the initial functions from the tree and the readers of part 4:"
  let c ← runMany edit 5 5 25 6 selBase
  let c ← runMany edit 8 8 40 3 selBase c
  report c (common.take 12)

#eval for k in List.range' 1 (names.length - 1) do notice k

#eval IO.println "BELOW Live OK"

end RangeLIS.BelowHalf.Dual.Cases
