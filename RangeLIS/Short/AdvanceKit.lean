import RangeLIS.Short.AdvanceMain

/-!
# Short proof: `legKit`

`legKitT_ok`: the kit with the program of the contract, from `lem_group_intervalsT`.  `legKitG_ok`: the same with the program `Grp.intsG` named.  The sizes of the stored numbers are in `ShortSizeKitLeg.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

theorem intervals_ok : IntervalsOk groupIntervalsT := fun b a => by
  obtain ⟨a', h⟩ := lem_group_intervalsT b a
  exact ⟨a', h AVer⟩

/-- **`C*.lean`.** -/
theorem legKitT_ok : legKit.Ok := legKitOf_ok intervals_ok

theorem intervalsG_ok : IntervalsOk Grp.intsG := fun b a => by
  obtain ⟨a', h⟩ := Grp.intervals_claim b a
  exact ⟨a', h AVer⟩

/-- The kit, with the proved program of lem:group-intervals. -/
def legKitG : LegKit := legKitOf Grp.intsG

/-- **`C*.lean`**, for the program. -/
theorem legKitG_ok : legKitG.Ok := legKitOf_ok intervalsG_ok

end RangeLIS.Short
