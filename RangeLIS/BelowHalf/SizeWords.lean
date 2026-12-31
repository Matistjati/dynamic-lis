module

public import RangeLIS.BelowHalf.FinalDefs
public import RangeLIS.CubeBlock.SizeNums
public import RangeLIS.BelowHalf.SizeHighBirth

/-!
# Every number in the state of `rangeLisS`

**`Words.state B C σ`**: all numbers that the state `σ` of the service stores are between `-B` and `B`, and the limits and the credit are at most `C`. `stored_small` (`SizeClosed.lean`) proves it.

This file is only the list, with the part for points, functions on intervals, static scores and **the insides of the short and leg indices** (`index`) in `CubeBlock/SizeNums.lean`. Each definition takes
one type apart by the pattern of its constructor, so every field occurs, with a condition or with `_`. The fields with `_` are:

* the array of the values (`_keys` in `file`): the numbers of the input, which are only compared and copied. `stored_small` says that it is the present array.
* Boolean values and the kind of a term.

In the state are two functions, the cuts `p` and `q` of a strip inside an index. The condition for them is that they behave as one of three programs that have captured small numbers (`Nums.eye`).

In a table (`Store.Table`) the condition is for every entry (`leaves`). Lengths of lists and arrays are not in the list, except the sizes of
the searched arrays inside an index, and the depths of its trees with sums (`RangeLIS/CubeBlock/SizeNums.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Words

open WaveLIS

export DynLIS.CubeBlock.Nums (pt seg segMap ref score halves vertex snap whole face)

variable (B : ℤ)

/-! ### Stores -/

/-- A lazy tree: values, tags, minima. -/
def node : Store.Node → Prop
  | .cold => True
  | .flat v => |v| ≤ B
  | .tag k m l r => |k| ≤ B ∧ |m| ≤ B ∧ node l ∧ node r

def vec : Store.Vec → Prop
  | ⟨lo, hi, d, t⟩ => |lo| ≤ B ∧ |hi| ≤ B ∧ (d : ℤ) ≤ B ∧ node B t

/-- A table, with the condition `f` for its entries. -/
def table {α : Type} (f : α → Prop) (T : Store.Table α) : Prop := |T.lo| ≤ B ∧ |T.hi| ≤ B ∧ (T.d : ℤ) ≤ B ∧ ∀ x ∈ T.t.leaves, f x

def dir : Store.Dir → Prop
  | ⟨a, b, c, d⟩ => segMap B a ∧ segMap B b ∧ segMap B c ∧ segMap B d

def mask : Store.Mask → Prop
  | ⟨rows, cols⟩ => dir B rows ∧ dir B cols

/-! ### Vectors, with their static oracle -/

def root : Route.Root → Prop
  | ⟨oracle, i, x, v⟩ => snap B oracle ∧ (i : ℤ) ≤ B ∧ |x| ≤ B ∧ vec B v

/-! ### Small pieces -/

/-- The short index or the leg indices of one term, with all numbers inside (`CubeBlock/SizeNums.lean`). -/
def index : Piece.TermGeo Frame.ShortI Frame.LegI → Prop
  | .short s => whole B B s
  | .high Ls => ∀ s, some s ∈ Ls → face B B s

def term : Term → Prop
  | ⟨_, l, h, v, w⟩ => |l| ≤ B ∧ |h| ≤ B ∧ |v| ≤ B ∧ |w| ≤ B

def entry : Entry → Prop
  | ⟨id, t, pts⟩ => (id : ℤ) ≤ B ∧ term B t ∧ ∀ p ∈ pts, pt B p

def part : Part → Prop
  | .leaf e => entry B e
  | .node c es l r => |c| ≤ B ∧ (∀ e ∈ es, entry B e) ∧ part l ∧ part r

/-- A selector. -/
def tree : Sel.Tree → Prop
  | .one l r => |l| ≤ B ∧ |r| ≤ B
  | .two l r sw p q => |l| ≤ B ∧ |r| ≤ B ∧ (∀ x ∈ sw, |x.1| ≤ B ∧ |x.2| ≤ B) ∧ tree p ∧ tree q

def layerSt : Piece.LayerSt → Prop
  | ⟨marks, ⟨one, two⟩⟩ => (∀ p ∈ marks, pt B p) ∧ tree B one ∧ tree B two

def termSt : Piece.TermSt → Prop
  | .short T => tree B T
  | .high Ls => ∀ L, some L ∈ Ls → layerSt B L

/-- An installation. -/
def inst : Piece.Inst Frame.ShortI Frame.LegI → Prop
  | ⟨p, birth⟩ => part B p ∧ table B (fun x => termSt B x.1 ∧ index B x.2) birth

def spot : Piece.Spot → Prop
  | ⟨n, T, bins, ws, x₀, x₁, a, b, n0, n1⟩ => (n : ℤ) ≤ B ∧ (T : ℤ) ≤ B ∧ (bins : ℤ) ≤ B ∧ (∀ w ∈ ws, (w : ℤ) ≤ B) ∧ |x₀| ≤ B ∧ |x₁| ≤ B ∧ |a| ≤ B ∧ |b| ≤ B ∧ |n0| ≤ B ∧ |n1| ≤ B

/-- A version of a small piece. -/
def ver : Frame.PieceI → Prop
  | ⟨q, Z₀, roots, s, g⟩ => spot B q ∧ (∀ p ∈ Z₀, pt B p) ∧ (∀ x ∈ roots, |x.1| ≤ B ∧ root B x.2) ∧ inst B s ∧ table B (index B) g

def cell : Piece.Cell → Prop
  | ⟨⟨i, lo, hi, c⟩, x0, ⟨b, G, u, z⟩⟩ => |i| ≤ B ∧ |lo| ≤ B ∧ |hi| ≤ B ∧ |c| ≤ B ∧ |x0| ≤ B ∧ vec B b ∧ vec B G ∧ vec B u ∧ vec B z

def termName : Piece.TermName → Prop
  | .short C => cell B C
  | .high Cs => ∀ C, some C ∈ Cs → cell B C.1 ∧ cell B C.2

def name : Frame.NameI → Prop
  | ⟨i, ⟨j, lo, b, t⟩⟩ => |i| ≤ B ∧ |j| ≤ B ∧ |lo| ≤ B ∧ vec B b ∧ table B (termName B) t

def legEdit : Piece.LegEdit → Prop
  | .one D => mask B D
  | .two D => mask B D

def termEdit : Piece.TermEdit → Prop
  | .short D => mask B D
  | .high Ds => ∀ D, some D ∈ Ds → legEdit B D

/-- A ticket, with the old version. -/
def ticket : Frame.TicketI → Prop
  | ⟨old, ⟨_, g, g', ts⟩, _⟩ => ver B old ∧ table B (index B) g ∧ table B (index B) g' ∧ ∀ x ∈ ts, entry B x.1 ∧ termEdit B x.2

/-! ### Routes -/

def link : Route.Cell Route.Root Frame.PieceI Frame.NameI → Prop
  | ⟨b, v, inp, nm⟩ => |b| ≤ B ∧ ver B v ∧ root B inp ∧ name B nm

def strand : Route.Strand Route.Root Frame.PieceI Frame.NameI → Prop
  | ⟨cells, out⟩ => (∀ c ∈ cells, link B c) ∧ root B out

def slab : Route.Slab Frame.PieceI → Prop
  | ⟨a, b, v, age, shelf⟩ => |a| ≤ B ∧ |b| ≤ B ∧ ver B v ∧ (age : ℤ) ≤ B ∧ table B (fun o => ∀ h, o = some h → |h| ≤ B) shelf

def line : Route.Line Route.Root Frame.PieceI Frame.NameI → Prop
  | ⟨src, run⟩ => pt B src ∧ strand B run

def family : Route.Family Route.Root Frame.PieceI Frame.NameI → Prop
  | ⟨lo, hi, slabs, lines⟩ => |lo| ≤ B ∧ |hi| ≤ B ∧ (∀ s ∈ slabs, slab B s) ∧ ∀ L ∈ lines, line B L

def duo : Route.Duo Route.Root Frame.PieceI Frame.NameI → Prop
  | ⟨main, inner⟩ => family B main ∧ ∀ F ∈ inner, family B F

def layer : Route.Layer Route.Root Frame.PieceI Frame.NameI → Prop
  | ⟨fwd, rot⟩ => duo B fwd ∧ duo B rot

/-- A high term. -/
def high : Route.High Route.Root Frame.PieceI Frame.NameI → Prop
  | ⟨X, Y, layers⟩ => |X| ≤ B ∧ |Y| ≤ B ∧ ∀ L ∈ layers, layer B L

/-- An entry of the log: the wave, the column, the version, the ticket. -/
def logged : Route.Entry Frame.PieceI Frame.TicketI → Prop
  | ⟨⟨_, lo, hi⟩, x, v, t⟩ => |lo| ≤ B ∧ |hi| ≤ B ∧ |x| ≤ B ∧ ver B v ∧ ticket B t

/-- A low term. -/
def low : Route.Low Route.Root Frame.PieceI Frame.TicketI Frame.NameI → Prop
  | ⟨Y, X, l, c, fwd, rot, saved, q₀, log, count⟩ => |Y| ≤ B ∧ |X| ≤ B ∧ |l| ≤ B ∧ |c| ≤ B ∧ family B fwd ∧ family B rot ∧ (∀ s ∈ saved, strand B s) ∧ root B q₀ ∧ (∀ e ∈ log, logged B e) ∧
      (count : ℤ) ≤ B

def leaf : Frame.LeafSt Frame.ShortI Frame.LegI → Prop
  | ⟨q, s, g, base, ins, outs, age⟩ => spot B q ∧ inst B s ∧ table B (index B) g ∧ (∀ p ∈ base, pt B p) ∧ (∀ p ∈ ins, pt B p) ∧ (∀ p ∈ outs, pt B p) ∧ (age : ℤ) ≤ B

/-! ### The service -/

/-- The state of a term of the outer partition. -/
def tri : Frame.Tri (Frame.LeafSt Frame.ShortI Frame.LegI) (Route.Low Route.Root Frame.PieceI Frame.TicketI Frame.NameI) (Route.High Route.Root Frame.PieceI Frame.NameI) → Prop
  | .leaf x => leaf B x
  | .low x => low B x
  | .high x => high B x

def epoch : Frame.Epoch (Frame.Tri (Frame.LeafSt Frame.ShortI Frame.LegI) (Route.Low Route.Root Frame.PieceI Frame.TicketI Frame.NameI) (Route.High Route.Root Frame.PieceI Frame.NameI)) → Prop
  | ⟨p, terms⟩ => part B p ∧ ∀ s, some s ∈ terms → tri B s

def env : Frame.Env → Prop
  | ⟨n, R, X, ws, bins, S, P, E⟩ => (n : ℤ) ≤ B ∧ (R : ℤ) ≤ B ∧ (X : ℤ) ≤ B ∧ (∀ w ∈ ws, (w : ℤ) ≤ B) ∧ (bins : ℤ) ≤ B ∧ (S : ℤ) ≤ B ∧ (P : ℤ) ≤ B ∧ (E : ℤ) ≤ B

/-- The sampled index. `U`, `Q`: the limits for a phase and for a query; `credit`: what the phases of the epoch have not used. -/
def frame (C : ℕ) : Frame.Frame Frame.epochS.State → Prop
  | ⟨v, U, Q, mirror, age, credit, live⟩ => env B v ∧ U ≤ C ∧ Q ≤ C ∧ (∀ p, some p ∈ mirror → (p : ℤ) ≤ B) ∧ (age : ℤ) ≤ B ∧ credit ≤ C ∧ ∀ x, live = some x → epoch B x

def lay : Gap.Lay → Prop
  | .leaf m xs => (m : ℤ) ≤ B ∧ ∀ x ∈ xs, |x| ≤ B
  | .node m l r => (m : ℤ) ≤ B ∧ lay l ∧ lay r

/-- The file. `_keys` are the values of the array. -/
def file : File → Prop
  | ⟨⟨n, s, H, w, l⟩, own, _keys⟩ => (n : ℤ) ≤ B ∧ (s : ℤ) ≤ B ∧ (H : ℤ) ≤ B ∧ (w : ℤ) ≤ B ∧ lay B l ∧ ∀ p, some p ∈ own → (p : ℤ) ≤ B

/-- **All numbers of the state.** -/
def state (C : ℕ) (σ : File × Frame.Frame Frame.epochS.State) : Prop := file B σ.1 ∧ frame B C σ.2

end RangeLIS.BelowHalf.Words
