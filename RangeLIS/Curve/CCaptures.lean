import RangeLIS.Curve.CStep
import RangeLIS.Curve.USStDefs
import RangeLIS.Curve.PCellKit
import RangeLIS.Curve.OCrossDefs

/-!
# What the functions that stay in a state read

**Paper:** `thm:levels`.

Some functions stay in the state of a group while later events write its arrays in place: the readers in the searches of a generation (`Birth.pick`, `Birth.base`, `FlatVer.pick`, `FlatVer.a`) and those in a capture (`Low.Plain`, `Low.Layered`).  `COST_MODEL.md` forbids to use an array in its old state.  Here it is proved that they do not:

* `kit_cell`, `height_cell`, `took_cell`: a program of `GroupSt.kit` at the term `C` depends on the one cell `cells[C.name]` and on nothing else of the array.
* A cell of a large crossing holds groups, whose arrays are written later.  `lend_bare`, `leg_bare`, `mark_bare`, `grab_bare` (high) and `lent_bare`, `kept_bare` (low): the readers that stay do not depend on these groups: they are the same with any other groups in their places.

The table of all such functions, with what each of them captures, is `CAPTURES.md` in this folder.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind

open Steps
open RangeLIS.BelowHalf.Store (Table)
open WaveLIS (Point)

/-! ### One cell of the array -/

namespace Comp

variable {T : Tools} {A A' : Maker} {s s' : GroupSt T A A'} {C : Term}

/-- **The programs of a term read one cell.** -/
theorem kit_cell (h : s.cells[C.name]? = s'.cells[C.name]?) :
    (s.kit.high C = s'.kit.high C ∧ s.kit.stand C = s'.kit.stand C ∧ s.kit.stay C = s'.kit.stay C ∧ s.kit.mark C = s'.kit.mark C ∧ s.kit.pts C = s'.kit.pts C ∧ s.kit.turned C = s'.kit.turned C) ∧
      s.kit.across C = s'.kit.across C ∧ s.kit.values C = s'.kit.values C ∧ s.kit.grab C = s'.kit.grab C ∧ s.kit.last C = s'.kit.last C ∧ s.kit.kept C = s'.kit.kept C := by
  have h1 : s.hi C = s'.hi C := by unfold GroupSt.hi; rw [h]
  have h2 : s.fl C = s'.fl C := by unfold GroupSt.fl; rw [h]
  unfold GroupSt.kit
  simp only [h1, h2, and_self]

/-- The heights that stay in the searches. -/
theorem height_cell (q q' : Lent) (h : s.cells[C.name]? = s'.cells[C.name]?) (γ : ℕ) : Quest.heightT (s.ask q) C γ = Quest.heightT (s'.ask q') C γ := by
  have h1 : (s.ask q).kit.mark C = (s'.ask q').kit.mark C := (kit_cell h).1.2.2.2.1
  unfold Quest.heightT
  rw [h1]

/-- The heights that stay in a capture. -/
theorem took_cell (h : s.cells[C.name]? = s'.cells[C.name]?) (γ : ℕ) : heightT s.terms C γ = heightT s'.terms C γ := by
  have h1 : s.terms.mark C = s'.terms.mark C := (kit_cell h).1.2.2.2.1
  unfold heightT
  rw [h1]

end Comp

/-! ### A high cell of a large crossing: its groups are not read -/

namespace Tall

variable {A : Maker}

/-- The leg with other groups. -/
def Flank.bare (F : Flank A) (K : Table (Kid A)) : Flank A := { F with kids := K }

/-- The layer with other groups. -/
def Layer.bare (L : Layer A) (K : Table (Kid A)) : Layer A := { L with one := L.one.bare K, two := L.two.bare K }

/-- **What a group is lent**; so the weights and clips in its searches. -/
theorem lend_bare (F : Flank A) (K : Table (Kid A)) (r : Net.Role) : (F.bare K).lend r = F.lend r := rfl

/-- **The legs of a layer at a date** (`rA`, `rC`), and its trees. -/
theorem leg_bare (L : Layer A) (K : Table (Kid A)) (fx : Fix) (γ : ℕ) :
    ((L.bare K).stand fx γ).rA = (L.stand fx γ).rA ∧ ((L.bare K).stand fx γ).rC = (L.stand fx γ).rC ∧ ((L.bare K).stand fx γ).tree = (L.stand fx γ).tree := ⟨rfl, rfl, rfl⟩

theorem nth_map {α : Type} (f : α → α) : ∀ (L : List α) (γ : ℕ), (Little.nthT (L.map f) γ).val = (Little.nthT L γ).val.map f ∧ (Little.nthT (L.map f) γ).cost = (Little.nthT L γ).cost
  | [], _ => ⟨rfl, rfl⟩
  | _ :: _, 0 => ⟨rfl, rfl⟩
  | _ :: L, γ + 1 => ⟨(nth_map f L γ).1, congrArg (1 + ·) (nth_map f L γ).2⟩

/-- **The marks.** -/
theorem mark_bare (c : Cell A) (K : Table (Kid A)) (γ : ℕ) (q : ℤ) :
    let c' : Cell A := { c with lays := c.lays.map fun L => L.bare K }
    ((kit A).mark c' γ q).val = ((kit A).mark c γ q).val ∧ ((kit A).mark c' γ q).cost = ((kit A).mark c γ q).cost := by
  intro c'
  obtain ⟨h1, h2⟩ := nth_map (fun L : Layer A => L.bare K) c.lays γ
  constructor
  · show (((Little.nthT (c.lays.map fun L => L.bare K) γ).val.map fun l => l.lay.ps.getD q.toNat (0, 0)).getD (0, 0)) = ((Little.nthT c.lays γ).val.map fun l => l.lay.ps.getD q.toNat (0, 0)).getD (0, 0)
    rw [h1, Option.map_map]; rfl
  · exact congrArg (· + _) h2

/-- **A captured leg**: the store `T` of the changes, and the scores at the last adoption. -/
theorem grab_bare (F : Flank A) (K : Table (Kid A)) (b t : ℕ) : ∃ T : Table Stripe, (F.grabT b t).val = fun i x => do
    let u ← (F.bare K).scoreT (F.sinceT t).val F.J.b i x
    let X ← T.get i
    match X with
    | none => return u
    | some X => do
      let w ← X.getT x
      return u + w := ⟨_, rfl⟩

end Tall

end RangeLIS.Curve.Ind

/-! ### A low crossing: its groups are not read -/

namespace RangeLIS.Curve.Low

open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.Curve.Ind (Maker)

variable {A : Maker}

/-- The crossing with other groups. -/
def Cross.bare (x : Cross A) (K K' : Table (Kid A)) : Cross A := { x with fwd := K, bwd := K' }

/-- **What a group is lent.** -/
theorem lent_bare (x : Cross A) (K K' : Table (Kid A)) (back : Bool) (k : ℕ) : (x.bare K K').lent back k = x.lent back k := rfl

/-- **The entries at the last opening.** -/
theorem kept_bare (x : Cross A) (K K' : Table (Kid A)) : (x.bare K K').keptT = x.keptT := rfl

end RangeLIS.Curve.Low
