import RangeLIS.Short.TheMore
import RangeLIS.Short.ShortSizeAxioms

/-!
# Short proof, sizes 11: the theorem for the one closed program

**Paper:** thm:main with `sec:limits`, "The size of the numbers".  Counterpart of `Curve.Size.curve_sized`.

**`the_sized`**: `the_curve` with the sizes of the file, the frame, the outermost state and the records of the questions (`rootLive`).  About the insides of the outermost group it says only what its view shows (`viewIn`); a further statement `Num` about them is put in with `the_sized_with`.  The units have theirs by themselves: `Leaf.leaf_in`, `Bottom.bottom_in`, `cells_in`, `cross_keeps`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

theorem the_sized_with {Num : GroupProp thePieces.asked.all.tower} (h : GroupRun thePieces.asked.all.tower Num) : CurveSized theOuter (rootLive thePieces Num) := short_sized thePieces_ok h

theorem the_sized : CurveSized theOuter (rootLive thePieces fun _ _ _ _ => True) :=
  the_sized_with (Num := fun _ _ _ _ => True) fun _ _ => ⟨fun _ => 0, by intros; trivial⟩

end RangeLIS.Short
