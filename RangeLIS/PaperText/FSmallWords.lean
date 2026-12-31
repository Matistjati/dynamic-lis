import RangeLIS.PaperText.FWholeParts
import RangeLIS.BelowHalf.SizeClosed

/-!
# Every number in the state of `textS`: the list

"The space … each number has `O(log n)` bits" ("Space" of a section of an earlier version of the text: `O(1)` words for a number).  **`Small.state B C σ`**: all numbers that the state `σ` of the program of the text stores are between `-B` and `B`, and the two limits and the
credit are at most `C`.  `text_stored_small` (`FSmall.lean`) proves it with the numbers `B`, `C` of the library's `stored_small`.

This file is only the list.  For the parts from the library (file, outer partition, leaves, insides of the small pieces, lazy stores, static scores) it uses the library's list `Words` (`BelowHalf/SizeWords.lean`, `CubeBlock/SizeNums.lean`).
Each definition takes one type apart by the pattern of its constructor, **with a name for every field**: a new field breaks the pattern, and a name that is not used is an error (`warningAsError`).  Names that begin with `_` are the fields without a
condition:

* `_keys` in `Words.file`: the values of the array, which are only compared and copied.  `text_stored_small` says that they are the present array.
* `_up`, `_fill`: the sign of a change in a ticket, in a note and in an event that waits, a Boolean.  In `Words.term`: the kind of a term.

**Random numbers.**  The numbers drawn from the bits are kept in one list, `ws` in the frame (`Words.env`), and each version of a small piece has it, too (`ws` in `Words.spot`); both have a condition for every number.  Ranks are not stored.  A layer is stored as
the sources of its routes (`src` in `line`) and as the marks of a small piece (`Words.layerSt`).

**Functions.**  No function is stored in the types of this file: the kit (`kitW`) is made again from the frame in every operation, and a profile over the static scores is stored as the oracle with the number and the slot of the source and a lazy store (`twin`).  Two functions are in a
short index, the cuts of a strip; `Words.index` asks that they are equal, as functions, to one of three programs with small numbers in them (`Nums.eye`).
So a captured number that changes neither a result nor a number of steps is not seen.  By reading, the captured numbers are also in other fields, which have conditions, with one exception: the array `lo` of the first strip of a leg (`K8.buildS`) is only in the function.
Its numbers are 1 and coordinates plus one of the pivots of the leg, which are stored (`src`).

**Dates and counters** have conditions: `age` of a piece, of a leaf and of the frame, `count` in `low`.  Not in the list: lengths of lists and arrays, and numbers that exist only during an operation.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option warningAsError true

namespace RangeLIS.PaperText.Below.Small

open RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Frame (leafTerms)
open RangeLIS.BelowHalf.Words (pt vec table inst index entry termEdit spot name leaf part env file snap)

variable (B : ℤ)

/-! ### Small pieces, with profiles over the doubled static scores -/

/-- A stored profile: the static scores, the number and the slot of the source, the changes. -/
def twin : Twin → Prop
  | ⟨scores, i, x, v⟩ => snap B scores ∧ (i : ℤ) ≤ B ∧ |x| ≤ B ∧ vec B v

/-- A version of a small piece: where it is, with the random numbers; the points of its birth; the profiles at its left cut; what its birth made; the present indices. -/
def ver : VerT → Prop
  | ⟨q, Z₀, roots, s, g⟩ => spot B q ∧ (∀ p ∈ Z₀, pt B p) ∧ (∀ x ∈ roots, |x.1| ≤ B ∧ twin B x.2) ∧ inst B s ∧ table B (index B) g

/-- A ticket, with the old version. -/
def ticket : TktT → Prop
  | ⟨old, ⟨_up, g, g', ts⟩, _up'⟩ => ver B old ∧ table B (index B) g ∧ table B (index B) g' ∧ ∀ x ∈ ts, entry B x.1 ∧ termEdit B x.2

/-! ### Routes -/

/-- One piece on the path of one source: its slab, the version, the input, the version of the input. -/
def cell : TCell Twin VerT NmT → Prop
  | ⟨a, b, v, inp, nm⟩ => |a| ≤ B ∧ |b| ≤ B ∧ ver B v ∧ twin B inp ∧ name B nm

/-- A source with its path. -/
def line : TLine Twin VerT NmT → Prop
  | ⟨num, src, cells, out⟩ => (num : ℤ) ≤ B ∧ pt B src ∧ (∀ c ∈ cells, cell B c) ∧ twin B out

/-- A piece, with the number of events since its birth and the search tree of its points. -/
def piece : TPiece VerT → Prop
  | ⟨a, b, v, age, pts⟩ => |a| ≤ B ∧ |b| ≤ B ∧ ver B v ∧ (age : ℤ) ≤ B ∧ table B (fun o => ∀ h, o = some h → |h| ≤ B) pts

def route : TRoute Twin VerT NmT → Prop
  | ⟨pieces, lines⟩ => (∀ p ∈ pieces, piece B p) ∧ ∀ l ∈ lines, line B l

/-- A high rectangle: its span, and both routes of each layer. -/
def pair : TPair Twin VerT NmT → Prop
  | ⟨fwd, bwd⟩ => route B fwd ∧ route B bwd

def high : highW.State → Prop
  | ⟨⟨l, w⟩, rows⟩ => (|l| ≤ B ∧ |w| ≤ B) ∧ ∀ p ∈ rows, pair B p

/-! ### The low rectangles: saved states and the log -/

/-- A ticket with its piece and the next version. -/
def tick : TTick VerT TktT → Prop
  | ⟨a, b, v, t⟩ => |a| ≤ B ∧ |b| ≤ B ∧ ver B v ∧ ticket B t

/-- A state of the forward route for an artificial input. -/
def saved : TState Twin VerT NmT → Prop
  | ⟨cells, out⟩ => (∀ c ∈ cells, cell B c) ∧ twin B out

def wave : Route.Wave → Prop
  | ⟨_up, lo, hi⟩ => |lo| ≤ B ∧ |hi| ≤ B

/-- One event in the log: the change of `q`, the slot, the tickets. -/
def note : TNote VerT TktT → Prop
  | ⟨dq, slot, tkts⟩ => wave B dq ∧ |slot| ≤ B ∧ ∀ t ∈ tkts, tick B t

/-- Both routes, the saved states with their numbers, the log, the number of events in it. -/
def runs : TLow Twin VerT TktT NmT → Prop
  | ⟨fwd, bwd, states, log, count⟩ => route B fwd ∧ route B bwd ∧ (∀ s ∈ states, |s.1| ≤ B ∧ saved B s.2) ∧ (∀ e ∈ log, note B e) ∧ (count : ℤ) ≤ B

/-- The numbers of a low rectangle that never change, with the paths of both routes. -/
def data : LowData → Prop
  | ⟨X, n, x₁, μ, z₂, S, G, pathF, pathB⟩ => |X| ≤ B ∧ |n| ≤ B ∧ |x₁| ≤ B ∧ |μ| ≤ B ∧ |z₂| ≤ B ∧ (S : ℤ) ≤ B ∧ (G : ℤ) ≤ B ∧ (∀ L ∈ pathF, pt B L) ∧ ∀ L ∈ pathB, pt B L

def low : lowW.State → Prop
  | ⟨D, L⟩ => data B D ∧ runs B L

/-! ### The service -/

/-- The structure of one outer rectangle. -/
def tri : Frame.Tri leafTerms.State lowW.State highW.State → Prop
  | .leaf x => leaf B x
  | .low x => low B x
  | .high x => high B x

def epoch : epochW.State → Prop
  | ⟨p, terms⟩ => part B p ∧ ∀ s, some s ∈ terms → tri B s

/-- The parameters with the random numbers, the limits `U`, `Q` for an event and a query, the mirror of the slots, the number of events since the start of the epoch, the credit, and the epoch. -/
def frame (C : ℕ) : Frame.Frame epochW.State → Prop
  | ⟨v, U, Q, mirror, age, credit, live⟩ => env B v ∧ U ≤ C ∧ Q ≤ C ∧ (∀ p, some p ∈ mirror → (p : ℤ) ≤ B) ∧ (age : ℤ) ≤ B ∧ credit ≤ C ∧ ∀ x, live = some x → epoch B x

/-- An event that waits for its turn during an assignment; it is not a part of the state. -/
def event : Phase → Prop
  | ⟨slot, idx, _fill⟩ => (slot : ℤ) ≤ B ∧ (idx : ℤ) ≤ B

/-- **All numbers of the state.** -/
def state (C : ℕ) (σ : File × Frame.Frame epochW.State) : Prop := file B σ.1 ∧ frame B C σ.2

end RangeLIS.PaperText.Below.Small
