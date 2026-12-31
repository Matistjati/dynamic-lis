import RangeLIS.PaperText.LFinal
import RangeLIS.PaperText.LSizeSpec
import RangeLIS.PaperText.KSizeWords

/-!
# Every number in the state of the whole program: the list

"All other stored numbers are slots, heights, scores, differences of scores, and sums of polynomially many numbers `±1`.  So each of them fits into `O(1)` words" ("Space" of a section of an earlier version of the text).  **`Num.state B C σ`**: all numbers that the state `σ` of `textT` stores are between `-B` and `B`,
and the two limits and the credit are at most `C`.  `text_stored_small_all` and `text_stored_small_events_all` (`LSmall.lean`) prove it, with the bounds of `text_stored_small`.

The list is `Small` (`FSmallWords.lean`) with the parts that are new: a version of an input (`nameWords`, with the live maxima), a leaf (`leafWords`, with its search tree), and the file (`file`: a number for each node, no lists).  As there, each definition takes one type apart by the pattern of its
constructor, **with a name for every field**; a name that is not used is an error, and names that begin with `_` are the fields without a condition: the values of the array (`_keys`, only compared and copied) and Boolean values.
What `FSmallWords.lean` says about random numbers, functions and dates holds here, too.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option warningAsError true

namespace RangeLIS.PaperText.Below.All.Num

open RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Words (pt table inst index part env)
open RangeLIS.PaperText.Below.Small (twin ver ticket piece tick wave note data)
open RangeLIS.PaperText.Below.TextFile (FileT Cnt)

variable (B : ℤ)

/-! ### Routes -/

/-- One piece on the path of one source: its slab, the version, the input, the version of the input. -/
def cell : TCell Twin VerT NmP → Prop
  | ⟨a, b, v, inp, nm⟩ => |a| ≤ B ∧ |b| ≤ B ∧ ver B v ∧ twin B inp ∧ nameWords B nm

/-- A source with its path. -/
def line : TLine Twin VerT NmP → Prop
  | ⟨num, src, cells, out⟩ => (num : ℤ) ≤ B ∧ pt B src ∧ (∀ c ∈ cells, cell B c) ∧ twin B out

def route : TRoute Twin VerT NmP → Prop
  | ⟨pieces, lines⟩ => (∀ p ∈ pieces, piece B p) ∧ ∀ l ∈ lines, line B l

/-- Both routes of a layer. -/
def pair : TPair Twin VerT NmP → Prop
  | ⟨fwd, bwd⟩ => route B fwd ∧ route B bwd

/-- A high rectangle: its span, and both routes of each layer. -/
def high : (highA smallT).State → Prop
  | ⟨⟨l, w⟩, rows⟩ => (|l| ≤ B ∧ |w| ≤ B) ∧ ∀ p ∈ rows, pair B p

/-- A state of the forward route for an artificial input. -/
def saved : TState Twin VerT NmP → Prop
  | ⟨cells, out⟩ => (∀ c ∈ cells, cell B c) ∧ twin B out

/-- Both routes, the saved states with their numbers, the log, the number of events in it. -/
def runs : TLow Twin VerT TktT NmP → Prop
  | ⟨fwd, bwd, states, log, count⟩ => route B fwd ∧ route B bwd ∧ (∀ s ∈ states, |s.1| ≤ B ∧ saved B s.2) ∧ (∀ e ∈ log, note B e) ∧ (count : ℤ) ≤ B

def low : (lowA smallT).State → Prop
  | ⟨D, L⟩ => data B D ∧ runs B L

/-- A leaf: its small piece, the search tree of its points, and the number of events since the piece was built. -/
def leaf : (leafT smallT).State → Prop := leafWords B fun s g => inst B s ∧ table B (index B) g

/-! ### The service -/

/-- The structure of one outer rectangle. -/
def tri : Frame.Tri (leafT smallT).State (lowA smallT).State (highA smallT).State → Prop
  | .leaf x => leaf B x
  | .low x => low B x
  | .high x => high B x

def epoch : (epochA (leafT smallT) smallT).State → Prop
  | ⟨p, terms⟩ => part B p ∧ ∀ s, some s ∈ terms → tri B s

/-- The parameters with the random numbers, the limits `U`, `Q` for an event and a query, the copy of the slots, the number of events since the start of the epoch, the credit, and the epoch. -/
def frame (C : ℕ) : Frame.Frame (epochA (leafT smallT) smallT).State → Prop
  | ⟨v, U, Q, mirror, age, credit, live⟩ => env B v ∧ U ≤ C ∧ Q ≤ C ∧ (∀ p, some p ∈ mirror → (p : ℤ) ≤ B) ∧ (age : ℤ) ≤ B ∧ credit ≤ C ∧ ∀ x, live = some x → epoch B x

/-- The numbers of the tree of the file. -/
def cnt : Cnt → Prop
  | .leaf m => (m : ℤ) ≤ B
  | .node m l r => (m : ℤ) ≤ B ∧ cnt l ∧ cnt r

/-- The file: slots in a leaf, height, number of leaves, the tree, the slots, the values. -/
def file : FileT → Prop
  | ⟨s, h, w, tree, own, _keys⟩ => (s : ℤ) ≤ B ∧ (h : ℤ) ≤ B ∧ (w : ℤ) ≤ B ∧ cnt B tree ∧ ∀ p, some p ∈ own → (p : ℤ) ≤ B

/-- **All numbers of the state.** -/
def state (C : ℕ) (σ : FileT × Frame.Frame (epochA (leafT smallT) smallT).State) : Prop := file B σ.1 ∧ frame B C σ.2

end RangeLIS.PaperText.Below.All.Num
