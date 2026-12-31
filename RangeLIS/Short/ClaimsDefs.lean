import RangeLIS.Short.ClaimsRoot
import RangeLIS.Short.Steep
import RangeLIS.Short.ContactsDefs

/-!
# Short proof, contract 2: helpers, terms, groups, lives

**Paper:** `sec:calculation`, `sec:sizes`, `sec:periods`, `sec:helpers`, `sec:finish`.

| words of the text | here |
|---|---|
| "its old scores are read directly"; "a *helper*, a service … that gives present values and a screen of the change"; an object is *finished* | `Side`, `Side.Good`: `old`, `diff`, `new`; `new` is right only if `fin` |
| "at most `C_c` flags and the price `P_c`"; "`k_c` events concern its object"; "If `k_c = 0`, nothing has changed" | the numbers `φ`, `ρ`, `k` of `Side.Good`; `Near … k`: the change is `k` signed patches through ordered states, **on the entries of the shape only**: for `k = 0` the other entries may have changed |
| ordinary term; high term with `Q` layers of pivots | `Body`, `TermView`, `LayerView` |
| what the group offers to the calculation: its terms, by ends and by sites, the marked terms, the starting legs | `GView` |
| "write the event into the list"; line 3 and 4 of *Save* (`finish`), lines 5 to 8 (`renew`) | `Cmd` |
| the programs of a group, of a unit | `GMaker` |
| a group in the true history, with the commands of its parent | `Life` |

**Why *Save* is two commands.** The parent advances (line 4) with the *old* terms and the *finished* helpers of the group.  So it needs the group between line 3 and line 5.  `finish`: suspensions of line 1, then everything inside is finished; the terms are still the old ones, and `new` is right.  `renew`: suspended units are replaced, low calculations are swept, and the present date becomes the date of the last save.
**Views cost nothing by themselves**: a `GView` is a record of programs; every number in it is behind `Steps`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Pass (Term)
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve (Screen Entry Path full)
open RangeLIS.Curve.Ind (Truth Place Seed)

/-! ### Helpers -/

/-- One matrix at two dates: the last save (`old`) and the present one.  `diff` and `flat` are about present minus old. -/
structure Side where
  old : Entry
  new : Entry
  diff : Screen
  flat : Curve.BoxTest

/-- **A right helper** on the entries of `S`: old matrix `A`, present matrix `B`, `k` events in between.  `ω`: price of a direct read; `κ`: price for each element of a list; `φ` flags and the price `ρ`.  `fin`: the object is finished, so `B` is read directly. -/
structure Side.Good (s : Side) (S : Shape) (A B : Mat) (k ω κ φ ρ : ℕ) (fin : Prop) : Prop where
  old : s.old.Reads S A ω
  /-- equality only on the entries of `S`: an event outside the span of a term changes the matrix of the place elsewhere -/
  path : Curve.Low.Near S k A B
  diff : s.diff.Good S (fun p z => B p z - A p z) κ φ ρ
  new : fin → s.new.Reads S B ω
  /-- "`Lemma signed` prepares them": the exact test of one box.  lem:query needs it, to put many finished periods together by lem:history -/
  flat : fin → Curve.Exact s.flat S (fun p z => B p z - A p z) ω

/-! ### Terms -/

/-- A layer: the pivots by increasing heights, with the numbers `1 … W`; the first legs at (site, pivot) and the second legs at (pivot, end). -/
structure LayerView where
  ps : Array PaperText.Below.Pt
  fst : Side
  snd : Side

def LayerView.W (l : LayerView) : ℤ := l.ps.size
/-- The pivot `p`. -/
def LayerView.mk' (l : LayerView) (p : ℤ) : PaperText.Below.Pt := l.ps.getD (p - 1).toNat (0, 0)

inductive Body
  | ord (s : Side)
  | high (ls : List LayerView)

/-- A term: sites `X₀ … X₁`, ends `C₀ … C₁`.  `rows`: for the cold start, the sites `x` such that `x + 1` is the height of a point of the span at the date of the last save, by increasing heights, and the last site.  `size`: one, and one for each pivot; `points`: at least the number of points of the span when the term was made. -/
structure TermView where
  box : Term
  leaf : Bool
  body : Body
  rows : List ℤ
  size : ℕ
  points : ℕ

/-- What a group offers.  Terms have numbers.  `ends z`, `sites x`: the terms with the end `z`, with the site `x`.  `marked`: the terms that an event has concerned since the last save.  `legs`: the starting legs, at (name of the source, height). -/
structure GView where
  all : Steps (List ℕ)
  term : ℕ → Steps (Option TermView)
  ends : ℤ → Steps (List ℕ)
  sites : ℤ → Steps (List ℕ)
  marked : Steps (List ℕ)
  legs : Side

/-! ### Programs -/

inductive Cmd
  | event (v : Ev)
  | finish
  | renew

/-- What is given at a birth: numbers, seed, place, its points in the order of their slots, its sources by increasing heights, and the name of the first source.  `x`: the size eq:size of the unit to which the part belongs; `mid`: the divider `μ` of a crossing or of a low rectangle.  A group does not look at `x` and `mid`, a unit without sources has `src = []`. -/
structure Given where
  N : Nums
  sd : Seed
  I : Place
  Z : List PaperText.Below.Pt
  src : List PaperText.Below.Pt
  i₀ : ℤ
  x : ℕ
  mid : ℤ

/-- **The programs of a group, or of a unit in it.**  `act s D c`: the command `c` at the date `D`; it returns the numbers of the terms that are new.  Old states stay readable. -/
structure GMaker where
  State : Type
  birth : Given → Steps State
  act : State → ℕ → Cmd → Steps (State × List ℕ)
  view : State → GView

/-- **The programs of a part that supplies one matrix**: a leg calculation, a low calculation, a starting unit, the structure for a fixed date. -/
structure SMaker where
  State : Type
  birth : Given → Steps State
  act : State → ℕ → Cmd → Steps State
  side : State → Side

/-! ### Lives -/

/-- One part through its life: what was given at the birth, and the commands with their dates, until `now`. -/
structure Life where
  G : Given
  cs : List (ℕ × Cmd)
  now : ℕ

def Cmd.event? : Cmd → Option Ev
  | .event v => some v
  | _ => none
def Cmd.isRenew : Cmd → Bool
  | .renew => true
  | _ => false
def Cmd.isFinish : Cmd → Bool
  | .finish => true
  | _ => false

namespace Life
variable (r : Life)

/-- The state after `k` commands. -/
def gplay (A : GMaker) : ℕ → A.State
  | 0 => (A.birth r.G).val
  | k + 1 => match r.cs[k]? with
    | some c => (A.act (gplay A k) c.1 c.2).val.1
    | none => gplay A k

def splay (A : SMaker) : ℕ → A.State
  | 0 => (A.birth r.G).val
  | k + 1 => match r.cs[k]? with
    | some c => (A.act (splay A k) c.1 c.2).val
    | none => splay A k

/-- `size + points` of a term of a view; a name without a term counts 1, since the parent looks at each new name. -/
def weight (V : GView) (j : ℕ) : ℕ := match (V.term j).val with
  | some τ => τ.size + τ.points
  | none => 1

/-- **The price of the command `k`, with the weights of the new terms**: the parent prepares these terms, and this is paid here. -/
def gprice (A : GMaker) (k : ℕ) : ℕ := match r.cs[k]? with
  | some c => (A.act (r.gplay A k) c.1 c.2).cost + ((A.act (r.gplay A k) c.1 c.2).val.2.map (weight (A.view (r.gplay A (k + 1))))).sum
  | none => 0

def sprice (A : SMaker) (k : ℕ) : ℕ := match r.cs[k]? with
  | some c => (A.act (r.splay A k) c.1 c.2).cost
  | none => 0

/-- The birth, with the weights of all terms. -/
def gbirth (A : GMaker) : ℕ := (A.birth r.G).cost + ((A.view (r.gplay A 0)).all.val.map (weight (A.view (r.gplay A 0)))).sum

/-- The date of the last save: that of the last `renew` among the first `k` commands, or the birth. -/
def saved (k : ℕ) : ℕ := (((r.cs.take k).filter fun c => c.2.isRenew).map Prod.fst).getLast?.getD r.G.I.D₀
/-- The present date: that of the last command. -/
def date (k : ℕ) : ℕ := ((r.cs.take k).map Prod.fst).getLast?.getD r.G.I.D₀
/-- The last command was `finish`. -/
def fin (k : ℕ) : Prop := ∃ D, (r.cs.take k).getLast? = some (D, .finish)
/-- The numbers of events and of saves among the first `k` commands. -/
def events (k : ℕ) : ℕ := (r.cs.take k).countP fun c => c.2.event?.isSome
def renews (k : ℕ) : ℕ := (r.cs.take k).countP fun c => c.2.isRenew
def finishes (k : ℕ) : ℕ := (r.cs.take k).countP fun c => c.2.isFinish

end Life

end RangeLIS.Short
