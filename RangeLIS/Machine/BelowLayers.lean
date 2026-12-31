import RangeLIS.Machine.Blocks
import RangeLIS.Headline.BelowHalf

/-!
# The operations of an epoch of the n^(4/9) structure as three programs

`eOpn` (a new epoch), `ePush` (one phase), `eAsk` (one query): the operations of `epochS`, with the terms (leaf, low, high) under them. Everything below is translated or has a rule by hand.
The frame around an epoch (stopped jobs, mirror, file) is in `BelowTop.lean`.
The functions that it shares with other results are in `Blocks.lean`. Functions that an index keeps are asked at numbers of at most half a word (`Setting.Half`, `half_domains_all`): with the domain "every integer" no
machine would satisfy the conditions.

**Not said here:** each certificate assumes its conditions `Safe`. That a real machine satisfies them is proved in `BelowJoin.lean` and the files that it imports.
-/

set_option maxHeartbeats 400000
set_option autoImplicit false
high_field DynLIS.CubeBlock.K8.Parts.sel DynLIS.CubeBlock.K8.Parts.wave
own_group DynLIS.CubeBlock.legsOps.S DynLIS.CubeBlock.legsOps.W
half_domains_all
open RangeLIS RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
namespace RangeLIS.BelowHalf.Frame.Layers

open WaveLIS (Point)

/-! The layers of `rangeLisS`, each with a name for its operations. -/

abbrev TState := Tri (LeafSt ShortI LegI) (Route.Low Route.Root PieceI TicketI NameI) (Route.High Route.Root PieceI NameI)
def tBuild (e : Env) (l : Entry) : Steps TState := (joinT leafTerms lowTerms highTerms).build e l
def tEdit (e : Env) (s : TState) (z : Point) (up : Bool) : Steps TState := (joinT leafTerms lowTerms highTerms).edit e s z up
def tAsk (e : Env) (s : TState) (i j : ℤ) : Steps ℤ := (joinT leafTerms lowTerms highTerms).ask e s i j
def T : TermOps := ⟨TState, tBuild, tEdit, tAsk⟩
example : T = joinT leafTerms lowTerms highTerms := rfl

abbrev EState := Epoch TState
def eOpn (e : Env) (Z : List Point) : Steps EState := (epochOps T).opn e Z
def ePush (e : Env) (s : EState) (z : Point) (up : Bool) : Steps EState := (epochOps T).push e s z up
def eAsk (e : Env) (s : EState) (i j : ℤ) : Steps ℤ := (epochOps T).ask e s i j
def E : EpochOps := ⟨EState, eOpn, ePush, eAsk⟩
example : E = epochS := rfl

end RangeLIS.BelowHalf.Frame.Layers
open RangeLIS.BelowHalf.Frame.Layers

keeps_functions tBuild tEdit tAsk eOpn ePush eAsk
auto tBuild
auto tEdit
auto tAsk
auto eOpn
auto ePush
auto eAsk
