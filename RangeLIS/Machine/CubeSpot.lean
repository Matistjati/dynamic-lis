import RangeLIS.Machine.CubeOwn
import RangeLIS.Machine.BlocksClaims
import RangeLIS.CubeOuter.SizeCube

/-!
# The conditions of the outer layers, 4: what is known at every call inside a block

The layers O3 to O6 work inside one block `(l, r]`. Their conditions follow from

* `Spot`: the block and the bounds of the size theorems (`Words.Site`), and `Room`: on this machine a fixed polynomial in the bounds is at most `Far σ = 2 ^ (L / 2)`;
* `Reads B d`: the reader `d` of a profile never returns more than `B`;
* `LayerOk`, `PartOk`, `Held`: the numbers in a layer, a short part, a block. `Words.Nums`, `K9.Leg`, `Words.Fine` are the invariants of the size theorems. They bound every number, but not the LENGTH of a stored list or
  array, and the conditions need lengths too (an array is searched, a list is counted). So there is a second invariant, `LayerTidy`, `PartTidy`, `RoomTidy`.

None of them speaks about the tape, or says that an answer is right. Only definitions. The theorems: `CubeSafeLayerReal.lean` (`layer_…`), `CubeSafePartReal.lean` (`part_…`), `CubeSafeCalm.lean` and `CubeSafeEvent.lean` (`block_…`), `CubeSafeTidyBlock.lean` (`Held` stays true).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open BlocksSafe (Room Far)
open Words (BlockT)

abbrev LegT := Words.LegT
abbrev ShortT := Words.ShortT

/-- The reader never returns more than `B`. The tails set of a chain gives such a reader on every tape: `Words.readS_small`. -/
def Reads (B : ℤ) (d : ℤ → Run ℤ) : Prop := ∀ i, |(d i).val| ≤ B

/-- **A block on a machine**: `(l, r]` with at most `M` cells, values up to `b`, `R` repetitions; `n` is the number that the block is told, `B` bounds all outer numbers. -/
structure Spot (σ : Setting) (T M R n b : ℕ) (l r B : ℤ) : Prop where
  site : Words.Site T M n b l r B
  strip : Words.Strip n l r
  low : B ≤ 5 * n
  room : Room σ (K9.cap (n + 1) n) (K9.grown (n + 1) n T)
  /-- the repetitions, and the length of the walk of the local event -/
  walk : 2 ^ 20 * ((R + 1 : ℤ) * (2 * M * (Nat.log 2 M + 1) + 1)) ≤ Far σ

/-! ### Lengths -/

structure LayerTidy (n : ℕ) (s : Layer LegT RowTree) : Prop where
  piv : s.front.ps.size ≤ n
  nums : s.nums.length ≤ n
  numA : s.numA.size ≤ n
  base : s.base.size ≤ n
  /-- so there are at most `2 B + 1` of them, if all are at most `B` -/
  news : s.news.Pairwise (· < ·)
  newA : s.newA.toList = s.news

structure PartTidy (n : ℕ) (s : ShortPart ShortT RowTree) : Prop where
  vals : s.vals.length ≤ n
  base : s.base.size ≤ n
  news : s.news.Pairwise (· < ·)
  newA : s.newA.toList = s.news

structure RoomTidy (R n : ℕ) (ρ : DynLIS.CubeOuter.Room (Layer LegT RowTree) (ShortPart ShortT RowTree)) : Prop where
  count : ρ.layers.length ≤ R
  layers : ∀ s ∈ ρ.layers, LayerTidy n s
  short : ∀ s ∈ ρ.short, PartTidy n s

/-! ### The invariants -/

/-- A layer whose legs were changed at most `k` times. -/
structure LayerOk (n k : ℕ) (B : ℤ) (s : Layer LegT RowTree) : Prop where
  nums : Words.Nums B s
  legs : K9.Leg ((n : ℤ) + 1) n k s.front.legs
  tidy : LayerTidy n s

/-- A short part whose index was changed at most `k` times. -/
structure PartOk (n k : ℕ) (B : ℤ) (s : ShortPart ShortT RowTree) : Prop where
  nums : Words.NumsS B s
  index : K9.Short ((n : ℤ) + 1) n k s.s
  tidy : PartTidy n s

/-- **A block** after at most `k` changes of a point; `X` are the points now. -/
structure Held (T M R n b : ℕ) (l r B : ℤ) (X : Grid) (k : ℕ) (s : BlockT) : Prop where
  fine : Words.Fine (legsAt T n l r) (shortsAt n l r) T M n b l r B X k s
  tidy : ∀ S ∈ s, ∀ ρ ∈ O5.rooms S, RoomTidy R n ρ

end RangeLIS.Machine.CubeSafe
