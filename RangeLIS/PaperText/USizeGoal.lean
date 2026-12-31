import RangeLIS.PaperText.USizeSpec
import RangeLIS.PaperText.LSmallWords

/-!
# The sizes of all stored numbers of the whole program, for free `S` (statement)

`stateQ L M H B C σ`: the list of all numbers in the state `σ` of `textQ serviceT leaf low high`: the file (`Num.file`), the parameters, the limits `U`, `Q` and the credit (at most `C`), the copy of the slots, the age, the partition (`Words.part`), and for each term the list of its kind: `L` leaf, `M` low, `H` high.
**`StoredSmall`**: they are small after any number of operations of any policy, on every tape.  **`StoredSmallEvents`**: also after every single event of the next assignment.  Both have the form of `text_stored_small_all`, `text_stored_small_events_all` (`LSmall.lean`).
**`GoalSized`**: this follows from `TermSized` for the three kinds.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Frame (Env TermOps)
open RangeLIS.PaperText.Below.TextFile (FileT serviceT)
open RangeLIS.PivotAlg (lg)

section list
variable {leaf low high : TermOps} (L : ℤ → leaf.State → Prop) (M : ℤ → low.State → Prop) (H : ℤ → high.State → Prop) (B : ℤ)

/-- The structure of one outer term. -/
def triQ : Frame.Tri leaf.State low.State high.State → Prop
  | .leaf x => L B x
  | .low x => M B x
  | .high x => H B x

/-- An epoch: the partition, and a structure for each term. -/
def epochN : (epochQ leaf low high).State → Prop
  | ⟨p, terms⟩ => Words.part B p ∧ ∀ s, some s ∈ terms → triQ L M H B s

/-- The parameters with the random numbers, the limits `U`, `Q` for an event and a query, the copy of the slots, the number of events since the start of the epoch, the credit, and the epoch. -/
def frameN (C : ℕ) : Frame.Frame (epochQ leaf low high).State → Prop
  | ⟨v, U, Q, mirror, age, credit, live⟩ => Words.env B v ∧ U ≤ C ∧ Q ≤ C ∧ (∀ p, some p ∈ mirror → (p : ℤ) ≤ B) ∧ (age : ℤ) ≤ B ∧ credit ≤ C ∧ ∀ x, live = some x → epochN L M H B x

/-- **All numbers of the state.** -/
def stateQ (C : ℕ) (σ : FileT × Frame.Frame (epochQ leaf low high).State) : Prop := All.Num.file B σ.1 ∧ frameN L M H B C σ.2

end list

/-- **All stored numbers are small**: at most `(n+2)^b`, and the limits and the credit at most `2^9 K lg^e n · n`; after `s` operations of any policy, on every tape. -/
def StoredSmall (leaf low high : TermOps) (L : ℤ → leaf.State → Prop) (M : ℤ → low.State → Prop) (H : ℤ → high.State → Prop) (b : ℕ) : Prop :=
  ∀ (K e a c S : ℕ) (A : List ℤ), Fit A.length S → ∀ (bits : List Bool) (π : Policy), π.Valid A.length → ∀ s : ℕ,
    let n := A.length
    let V := textQ serviceT leaf low high K e a c S
    let r := V.reach π s (V.start bits A).val []
    stateQ L M H (((n : ℤ) + 2) ^ b) (2 ^ 9 * (K * lg n ^ e * n)) r.1 ∧ r.1.1.keys = (arrayRun A r.2).toArray

/-- **The same after every single event** of the next assignment `A[p] := v`: `R` is the file after the assignment with the list of its events, and `zs` are the events that the grid has got. -/
def StoredSmallEvents (leaf low high : TermOps) (L : ℤ → leaf.State → Prop) (M : ℤ → low.State → Prop) (H : ℤ → high.State → Prop) (b : ℕ) : Prop :=
  ∀ (K e a c S : ℕ) (A : List ℤ), Fit A.length S → ∀ (bits : List Bool) (π : Policy), π.Valid A.length → ∀ (s p : ℕ), p < A.length → ∀ v : ℤ,
    let n := A.length
    let V := textQ serviceT leaf low high K e a c S
    let r := V.reach π s (V.start bits A).val []
    let R := (TextFile.assignT r.1.1 p v).val
    let I := indexQ (epochQ leaf low high) K e a c S
    (V.assign r.1 p v).val = (R.1, (I.pushS r.1.2 R.2).val) ∧ (∀ z ∈ R.2, Small.event (((n : ℤ) + 2) ^ b) z) ∧ R.1.keys = (arrayRun A (r.2 ++ [(p, v)])).toArray ∧
      ∀ zs, zs <+: R.2 → stateQ L M H (((n : ℤ) + 2) ^ b) (2 ^ 9 * (K * lg n ^ e * n)) (R.1, (I.pushS r.1.2 zs).val)

/-- **For the frame**: the sizes of the whole program from those of the three kinds of terms. -/
def GoalSized : Prop := ∀ (leaf low high : TermOps) (L : ℤ → leaf.State → Prop) (M : ℤ → low.State → Prop) (H : ℤ → high.State → Prop) (b₁ b₂ b₃ : ℕ),
  TermSized leaf L .leaf b₁ → TermSized low M .low b₂ → TermSized high H .high b₃ → ∃ b, StoredSmall leaf low high L M H b ∧ StoredSmallEvents leaf low high L M H b

end RangeLIS.PaperText.Below.Trade
