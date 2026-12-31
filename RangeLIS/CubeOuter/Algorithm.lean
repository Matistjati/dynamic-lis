module

public import RangeLIS.CubeBlock.SelProg
public import RangeLIS.CubeBlock.StripMain
public import RangeLIS.CubeBlock.SnapDefs
public import RangeLIS.CubeBlock.StoreDefs
public import RangeLIS.CubeBlock.WaveDefs
public import RangeLIS.CubeBlock.LegsProg
public import RangeLIS.CubeBlock.FaceDefs
public import RangeLIS.CubeOuter.TreeDefs
public import RangeLIS.CubeOuter.CutDefs
public import RangeLIS.CubeOuter.LayerDefs
public import RangeLIS.CubeOuter.ShortDefs
public import RangeLIS.CubeOuter.CalmDefs
public import RangeLIS.CubeOuter.EventProg
public import RangeLIS.CubeOuter.ChainDefs

/-!
# Whole-array LIS in `Õ(n^(1/3))` for each assignment: the program, put together

Definitions only. The parts are written for any implementation of the parts that they use; here each gets the real one. From the inside out:

* `sideOps`: the scores from the pivots of one layer to the right boundary (`CubeBlock/LegsProg.lean`), made of a store of points and of columns (`StoreDefs`),
  static scores (`SnapDefs`), a selector (`SelProg`), kernels of strips (`StripDefs`) and the wave (`WaveDefs`);
* `legsAt`, `shortsAt`: the same in the coordinates of the array (`FaceDefs`);
* `longAt`, `shortAt`: one layer of pivots, one short window (`CubeOuter/LayerDefs`, `ShortDefs`), with row trees (`TreeDefs`);
* `quietAt`: a block without local events (`CalmDefs`), with its windows and layers (`CutDefs`) and the table of rooms (`CalmTable`);
* `blockAt`: a block (`EventProg`);
* `cubeOps`: the chain of all blocks with clocks (`ChainDefs`).

The proofs: `CubeOuter/Final.lean`. The final theorem: `RangeLIS/Headline/CubeTime.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open CubeBlock RangeLIS.Steps

/-- One side of a layer. -/
def sideOps := legsOps domOps snapOps (K5.selOps mapOps) (stripOps domOps) waveOps

/-- The scores from and to the pivots of a layer. -/
def legsAt (T n : ℕ) (l r : ℤ) := legOps sideOps T n l r

/-- The scores inside a short window. -/
def shortsAt (n : ℕ) (l r : ℤ) := CubeBlock.shortOps (stripOps domOps) n l r

/-- One layer of pivots. -/
def longAt (T n : ℕ) (l r : ℤ) := layerOps (legsAt T n l r) treeOps

/-- One short window. -/
def shortAt (n : ℕ) (l r : ℤ) := shortPartOps (shortsAt n l r) treeOps

/-- A block without local events. -/
def quietAt (M R T c n : ℕ) (l r : ℤ) :=
  blockOps (M := M) (R := R) ⟨cutter, longAt T n l r, O3.pivot, shortAt n l r, tableOps M _ _⟩ T c fun s _ _ _ _ => return (s, none)

/-- What a local event uses. -/
def kitAt (M R T c n : ℕ) (l r : ℤ) :=
  O6.Kit.mk (quietAt M R T c n l r) (tableOps M _ _) (longAt T n l r) (O3.half (legsAt T n l r)) (shortAt n l r) (O6.fuelOf T M R c)

/-- A block. -/
def blockAt (M R T c n : ℕ) (l r : ℤ) := O6.eventOps (kitAt M R T c n l r)

/-- The whole structure, for blocks of `M` cells, windows of height about `T`, and `R` repetitions of every layer. A layer is kept if it has at most its
average size. -/
def cubeOps (T M R : ℕ) := chainOps (O7.Blocks.of (blockAt M R T 1)) T

end DynLIS.CubeOuter
