import RangeLIS.PaperText.XGapSpec
import RangeLIS.PaperText.XGrowTurn

/-!
# Lists of any length: what is stored (definitions only)

`Past`: the last build and the requests since then.  `memV`: the memory of `growV`: that of the structure of the last build, also while it serves the next request (this is in `mem`), three numbers, and, if the next update builds anew, **all steps** for reading the list and for the new build: "during a build the old and the new structure exist together".  Whatever a build stores was written in one of its steps.

The random bits that no build has read yet are not counted: a program draws them when it builds.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap

/-- The random bits at hand and the list at the last build, and the requests since then. -/
structure Past where
  tape : List Bool
  list : Arr
  reqs : List (Op Edit)

variable (W : ℕ → Dyn (List Bool) Arr (ℕ × Option ℤ)) (bits : ℕ → Steps ℕ) (n : ℕ)

/-- "After `⌊ℓ/2⌋ + 1` insertions and deletions we build anew." -/
def Past.next (p : Past) (q : Op Edit) : Past :=
  if isMove q = true ∧ movesIn p.reqs = max n p.list.length / 2 then ⟨p.tape.drop (bits (max n p.list.length)).val, dataOn freeW p.list (p.reqs ++ [q]), []⟩ else ⟨p.tape, p.list, p.reqs ++ [q]⟩

def pastOf (w : List Bool) (xs : Arr) (qs : List (Op Edit)) : Past := qs.foldl (Past.next bits n) ⟨w, xs, []⟩

/-- The steps for a build at the update `e`: to read the list, and to build. -/
def turnCost (σ : GrowSt W) (e : Edit) : ℕ :=
  let S := ((gapV (W σ.size) (2 * σ.size)).edit (σ.lay, σ.st) e).val
  (listG S.1).cost + (buildV W bits n σ.rest (listG S.1).val).cost

/-- **The memory of `growV`**, if `mem ℓ` is that of the structure for `2 ℓ` places.  The first condition says that the state is that of the last build after the requests since then. -/
def memV (ok : ℤ → Prop) (mem : ℕ → Mem (List Bool) Arr Edit) : Mem (List Bool) Arr Edit := fun w xs qs M =>
  let σ : GrowSt W := stateOn (growV W bits n) ((growV W bits n).start w xs).val qs
  let p := pastOf bits n w xs qs
  let V := gapV (W σ.size) (2 * σ.size)
  let u := p.tape.take (bits σ.size).val
  stateOn V (V.start u p.list).val p.reqs = (σ.lay, σ.st) ∧
    ∃ M₀, mem σ.size u p.list p.reqs M₀ ∧ M₀ + 3 ≤ M ∧ ∀ e : Edit, ListOk ok (.edit e) → e.moves = true → σ.left = 0 → M₀ + 3 + turnCost W bits n σ e ≤ M

end RangeLIS.PaperText.XGap
