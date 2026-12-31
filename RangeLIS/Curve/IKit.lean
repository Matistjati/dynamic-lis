import RangeLIS.Curve.ITruth
import RangeLIS.Curve.EOuterDefs
import RangeLIS.Curve.OOpenStatements
import RangeLIS.Curve.SRawDefs
import RangeLIS.Curve.HGiven

/-!
# The induction for the interior: what the program of a group is, and how it is used

**Paper:** `thm:levels`.

| text | here |
|---|---|
| D1, "A group has either no such names, one fixed list of `N ≲ S` real names exposed at the parent's adoptions, or the family of the parent low program" | `Fam`; the commands `expose`, `open_` |
| "New family construction by an enclosing sweep or an enclosing profile adoption is charged there" | `Lent`: the parent keeps the family and lends its readers; the group stores none of them |
| "Order of evaluation": "update physical children before their parent. Complete due adoptions on the old incoming inputs … then expose its new family" | `Right.order`: a change of the family is the last command of its date; at that date the group serves the old and the new period |
| P1, "An external **period** starts at `u`" | `Script.Period`: from a change to the next one, both dates included |
| O3, "assume direct entries … A private calculation at any date … changing no clock" | `Maker.capture`, `Maker.block`: a value, not a new state |

**No program is existential.**  A `Maker` is a tuple of programs; the step of the induction is an explicit map of makers (`IStep.lean`).  What only the statements use is in `Spec` and `Meaning`, which no program gets.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.High (mx)

/-! ### Incoming families -/

/-- A family at the entrance of a group: the names `n₀ … n₁`, the name `i` on the heights `lo i … e`; `f π` are the frozen profiles of the period that starts at the date `π`.  `real`: names of the parent's high layer, at most `S`; otherwise the artificial names of the parent's low crossing. -/
structure Fam where
  real : Bool
  n₀ : ℤ
  n₁ : ℤ
  lo : ℤ → ℤ
  f : ℕ → Mat

/-- Names × entrance heights. -/
def Fam.shape (φ : Fam) (e : ℤ) : Shape := ⟨φ.n₀, φ.n₁ + 1, e + 1, φ.lo⟩

/-- **What a group may assume of the frozen family of one period** (P1, O1): fixed names and clips; increasing differences; terminal steps zero or one. -/
structure Fam.Ok (φ : Fam) (I : Place) (n S π : ℕ) : Prop where
  names : φ.n₀ ≤ φ.n₁ ∧ φ.n₁ - φ.n₀ ≤ n
  few : φ.real = true → φ.n₁ + 1 - φ.n₀ ≤ S
  whole : φ.real = false → ∀ i, φ.lo i = I.d
  clip : ∀ i i', φ.n₀ ≤ i → i ≤ i' → i' ≤ φ.n₁ → I.d ≤ φ.lo i ∧ φ.lo i ≤ φ.lo i' ∧ φ.lo i' ≤ I.e
  rises : Rising (φ.shape I.e) (φ.f π)
  steps : ∀ i x, (φ.shape I.e).Feas i x → (φ.shape I.e).Feas i (x + 1) → φ.f π i x ≤ φ.f π i (x + 1) ∧ φ.f π i (x + 1) ≤ φ.f π i x + 1
  small : ∀ i x, (φ.shape I.e).Feas i x → |φ.f π i x| ≤ n

/-- **What the parent lends at the present date**: the readers of the family, and of the profiles behind the group at the start of each period ("direct profiles at `u` on the cuts of every route"). -/
structure Lent where
  n₀ : ℤ
  n₁ : ℤ
  low : ℤ → Steps ℤ
  read : ℕ → Entry
  out : ℕ → Entry

/-- **They are right for the period `π`**, for `κ₀` steps a read.  `κ₀` is a fixed power of the logarithm and not a constant of the induction: "All later reads use these direct versions", "No evaluation follows a chain back". -/
structure Lent.Right (q : Lent) (φ : Fam) (W : Truth) (I : Place) (κ₀ π : ℕ) : Prop where
  names : q.n₀ = φ.n₀ ∧ q.n₁ = φ.n₁
  low : ∀ i, φ.n₀ ≤ i → i ≤ φ.n₁ → (q.low i).val = φ.lo i ∧ (q.low i).cost ≤ κ₀
  read : (q.read π).Reads (φ.shape I.e) (φ.f π) κ₀
  out : (q.out π).Reads (φ.shape I.e) (fun i j => mx (φ.lo i) j fun x => φ.f π i x + I.score W π x j) κ₀

/-! ### Programs of a group -/

/-- What the parent tells a group.  `expose L`: the next family of real names, by its changes on intervals of heights; the first one comes at the birth, with `L = []`.  `open_ C V`: the next artificial family, with the direct data `C` of this group at this date and the versions `V` of its searches, both from O3. -/
inductive Cmd (Cap : Type)
  | event (v : Ev)
  | expose (L : List Shift)
  | open_ (C : Cap) (V : Low.Versions Low.Ver)

def Cmd.change {Cap : Type} : Cmd Cap → Bool
  | .event _ => false
  | _ => true

/-- The size of the grid and the random integers of B3. -/
structure Seed where
  X : ℕ
  n : ℕ
  χ : Array ℕ

def Truth.seed (W : Truth) : Seed := ⟨W.X, W.n, Array.ofFn W.χ⟩

/-- **The programs of a group.**  The notes of all groups are lists (name of a layer, first contact), the form of H and S2.  All dates are dates of the file.
`birth`: from the points of the slab in the order of their slots; no family is there.  `act`: one command.  The other fields read the state and do not change it:
`test s t`: the raw tests between two dates (S2 on T5); `desk π t`: the services P2, P3 between the start `π` of a period and the date `t`; `capture t`: the private direct data of all terms at the date `t`; `block`: the searches of O3 on them; `door t`: the exterior (E1). -/
structure Maker where
  State : Type
  Cap : Type
  birth : Seed → Place → List PaperText.Below.Pt → Steps State
  act : Lent → State → ℕ → Cmd Cap → Steps State
  test : State → ℕ → ℕ → List (Case (Notes ℕ)) → Steps (List Bool)
  desk : Lent → State → ℕ → ℕ → Pass.Desk (Notes ℕ)
  capture : State → ℕ → Steps Cap
  block : Cap → Low.Block Low.Ver
  door : State → ℕ → Rates.Door

/-! ### A life -/

/-- **One group through its life until the date `now`**: the place, the family, the points at the birth, and the commands with their dates.  `Q k`: what the parent lends after `k` commands; the command `k` itself already gets `Q (k+1)`. -/
structure Script (A : Maker) where
  I : Place
  φ : Fam
  Q : ℕ → Lent
  Z : List PaperText.Below.Pt
  cs : List (ℕ × Cmd A.Cap)
  now : ℕ

namespace Script

variable {A : Maker} (r : Script A)

/-- The state after the first `k` commands. -/
def play (sd : Seed) : ℕ → A.State
  | 0 => (A.birth sd r.I r.Z).val
  | k + 1 => match r.cs[k]? with
    | some c => (A.act (r.Q (k + 1)) (play sd k) c.1 c.2).val
    | none => play sd k

/-- The price of the command `k`. -/
def price (sd : Seed) (k : ℕ) : ℕ := match r.cs[k]? with
  | some c => (A.act (r.Q (k + 1)) (r.play sd k) c.1 c.2).cost
  | none => 0

/-- The birth and the **events** among the first `k` commands.  The changes of the family are paid by the parent. -/
def work (sd : Seed) (k : ℕ) : ℕ := (A.birth sd r.I r.Z).cost + ∑ m ∈ (Finset.range k).filter (fun m => ∃ c ∈ r.cs[m]?, c.2.change = false), r.price sd m

/-- After `k` commands the present date can be `D`: all events until `D` have come; a change of the family at the date `D` may still come. -/
structure Upto (k D : ℕ) : Prop where
  le : k ≤ r.cs.length ∧ r.I.D₀ ≤ D ∧ D ≤ r.now
  past : ∀ c ∈ r.cs.take k, c.1 ≤ D
  future : ∀ c ∈ r.cs.drop k, D ≤ c.1 ∧ (c.2.change = false → D < c.1)

/-- The dates of the changes of the family among the first `k` commands. -/
def starts (k : ℕ) : List ℕ := ((r.cs.take k).filter fun c => c.2.change).map Prod.fst

/-- **`π … π'` is a period**: from a change of the family to the next one, or to the present date `D`.  The date `π'` belongs to both periods. -/
def Period (k D π π' : ℕ) : Prop := ∃ m, (r.starts k)[m]? = some π ∧ π' = (r.starts k)[m + 1]?.getD D

end Script

/-- What a group means, for the whole life; only for statements.  `G`: its history (T4); `recs`: the records (D2), `PC`, `AC`: the two rows of the table of D1 for each term, `low`: the term is the low crossing; `note t x j a`: `a` is a right note for the edge `(x, j)` at the date `t`.  Histories use the clock of the group, notes the dates of the file. -/
structure Meaning where
  G : History
  recs : ℕ → Finset ℤ
  PC : Term → ℕ
  AC : Term → ℕ
  low : Term → Bool
  note : ℕ → ℤ → ℤ → Notes ℕ → Prop

/-- The meaning of the programs; only for statements.  `means C k s w`: the version `s` of the term `k` of `block C` has the weights `w`. -/
structure Spec (A : Maker) where
  of : Truth → Script A → Meaning
  means : A.Cap → ℕ → Low.Ver → (ℤ → ℤ) → Prop

/-- The events of a place with their dates. -/
def Place.dated (W : Truth) (I : Place) (u t : ℕ) : List (ℕ × Ev) := (List.range' (u + 1) (t - u)).flatMap fun D => (I.own W (D - 1) D).map fun v => (D, v)

def Cmd.event? {Cap : Type} : Cmd Cap → Option Ev
  | .event v => some v
  | _ => none

/-- **The parent uses the group rightly**: the true points and events of the place, right families, right readers, and at an opening the group's own direct data with right versions.  Nothing is said about how the parent has found them. -/
structure Script.Right {A : Maker} (r : Script A) (Z : Spec A) (W : Truth) (S κ₀ : ℕ) : Prop where
  place : r.I.Ok W
  list : (∀ c, c ∈ r.Z ↔ c ∈ r.I.pop W r.I.D₀) ∧ r.Z.Pairwise fun c c' => c.1 < c'.1
  span : r.I.D₀ ≤ r.now ∧ r.now ≤ W.es.length
  order : r.cs.Pairwise fun c c' => c.1 ≤ c'.1 ∧ (c.2.change = true → c.1 < c'.1)
  inside : ∀ c ∈ r.cs, r.I.D₀ ≤ c.1 ∧ c.1 ≤ r.now
  events : (r.cs.filterMap fun c => c.2.event?.map fun v => (c.1, v)) = r.I.dated W r.I.D₀ r.now
  fam : ∀ c ∈ r.cs, c.2.change = true → r.φ.Ok r.I W.n S c.1
  lent : ∀ k, ∀ π ∈ r.starts k, (r.Q k).Right r.φ W r.I κ₀ π
  exposed : ∀ k D L, r.cs[k]? = some (D, .expose L) → r.φ.real = true ∧ ((r.starts k = [] ∧ L = [] ∧ D = r.I.D₀) ∨ ∃ π, (r.starts k).getLast? = some π ∧ ∀ i x, (r.φ.shape r.I.e).Feas i x → r.φ.f D i x = r.φ.f π i x + nameLine L i x)
  opened : ∀ k D C V, r.cs[k]? = some (D, .open_ C V) → r.φ.real = false ∧ C = (A.capture (r.play W.seed k) D).val ∧ V.Is (A.block C) (Z.means C) r.φ.n₀ r.φ.n₁ (r.φ.f D) κ₀

end RangeLIS.Curve.Ind
