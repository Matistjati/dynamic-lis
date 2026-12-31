import RangeLIS.Machine.CubeFinalInit
import RangeLIS.Machine.CubeRoomRules
import RangeLIS.Machine.CubeRoomShape

/-!
# The space clause of `WholeLIS`: the statement for the two programs

`initU` (`CubeFinalInit.lean`), `progV`: the programs `startCode q`, `stepCode` of `CubeMachine.lean`, without the count of steps that these return. They have the form that `Statement.lean` wants: `initU` maps
`(array, (B, q))` to a state; `progV` maps `(state, operation)` to `(state, answer)`. There is one of each for all `q`.

`Along`: the conditions of `step_machine` for the assignments that are really made, one after the other.

`RoomStmt`: before every operation, for every number of operations, at most `c (N + M + t₀ + M (t + 1))` pairs can be reached from the program and the state. `N`: length of the array; `M = T ^ 2`: half a period;
`t₀`, `t`: machine steps of preprocessing and of one assignment. `c` depends on the two programs only, not on `q`, not on the word size, not on the number `s` of operations.
Inside an operation three pairs for each step come on top (`RunB.run`).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.CubeRoom

open V DirectLIS
open DynLIS.CubeOuter (side)
open Final (Heap Event cell listOf)

/-- The program of an assignment. -/
noncomputable def progV : V := seq stepCode fst

/-- The table of ranks that the tape gives. -/
abbrev table (words : ℕ → ℕ) (T R : ℕ) : Tape (Shared.Scale (T ^ 2)) R := ofWords words T (T ^ 2) R

/-- The next `m` operations from the state `W` are assignments of a value; the numbers fit; the conditions `StepSafe` hold; and the steps can be counted. -/
def Along (σ : Setting) (words : ℕ → ℕ) (T R : ℕ) (policy : List ℤ → Final.Op) : ℕ → CubeState → List ℤ → Prop
  | 0, _, _ => True
  | m + 1, W, seen => ∃ (x : ℕ) (v : ℤ), policy seen = .assign x (some v) ∧ σ.fits x ∧ σ.fits v ∧ StepSafe σ T R (table words T R) W (x, v) ∧
      (stepTop words (T, R, W) (x, v)).cost ≤ σ.lim ∧
      Along σ words T R policy m (stepTop words (T, R, W) (x, v)).val.1.2.2 (((stepTop words (T, R, W) (x, v)).val.2 : ℤ) :: seen)

/-- **The space between two operations.** -/
def RoomStmt : Prop := ∀ I P : Final.Tree, I.val = initU → P.val = progV → ∃ c : ℕ, ∀ (q : ℕ) (σ : Setting) (M : Final.Machine), Sim.Matches σ M → σ.W = σ.L → σ.Slow 2 → σ.Room topQ →
  ∀ (a₀ : DynLIS.Arr) (N B s t₀ t : ℕ) (words : ℕ → ℕ) (policy : List ℤ → Final.Op), a₀.length = N → (∀ y, some y ∈ a₀ → σ.fits y) → σ.fits B → Prep σ N q →
    let T := side (N + 3); let R := repetitions (N + 3) q
    OnTape σ R words → StartSafe σ T R B (table words T R) a₀ → (startTop q words a₀ B).cost ≤ σ.lim → Along σ words T R policy s (startTop q words a₀ B).val.2.2 [] →
    let (h, i) := I.load #[]
    let (h, p) := P.load h
    let (h, x) := (Final.Tree.pair (listOf (a₀.map cell)) (.pair (.num B) (.num q))).load h
    ∀ (h' : Heap) (d : Final.Word) (es : List Event), Sim.RunsT M t₀ h i x h' d → Sim.RunT M p policy s h' d [] es → (∀ e ∈ es, e.time ≤ t) →
      Sim.RunB M p policy (c * (N + T ^ 2 + t₀ + T ^ 2 * (t + 1) + 1)) t s h' d [] es

end RangeLIS.Machine.CubeRoom
