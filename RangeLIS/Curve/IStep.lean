import RangeLIS.Curve.IGoals
import RangeLIS.Curve.IStage

/-!
# The step of the induction: from `h - 1` to `h`, split into its parts

**Paper:** `thm:levels`.

Every part is a statement about one explicit program `Φ` with the meaning `Ψ`: "for one `b`, all numbers that are large enough (`Big b`), and every life of such a group (`Setting`), …".  The constants are multiplied out in `IInduct.lean`.

| part | from | text |
|---|---|---|
| `FramePart` | **children**, only for `Frame.same` of large cells | T4, D2 |
| `SmallPart` | frame | B4, B5 |
| `HighPart` | frame, **children `st.high`** | D4, P1–P6, T1–T3; (26)–(31) |
| `LowPart` | frame, **children `st.low`** | D5, O1–O4; (32) |
| `TestPart` | frame, terms | S2, T5 |
| `CapturePart` | frame, terms | O3 for one group, (24) |
| `SearchPart` | frame, terms, captures | R2, R5, O4 at a birth |
| `DeskPart` | frame, terms, searches, tests | P2, P3, H, R3, S5 |
| `DoorPart` | frame, terms | E1, E2 |
| `HonestPart` | frame | D6, every step is in an account |
| `WorkPart` | frame, terms, searches' costs, honest | D6, (33), (34) |

**Who uses whom.**  The table is the order; no part uses a later one.  The children enter only in two parts, and in one field of the frame; what they cost is in the `Dues` of these (`Claims.total`).  `HighPart` and `LowPart` do not use each other: `A_high(i, v)` in (32) belongs to a **child** of the low crossing and is in `Serves.capture` of that child.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open RangeLIS.PaperText.Below (bits)

/-- The numbers of a step at the place `st`, with the power `b` of the logarithm: the slack in (23a) and in the conditions of the place, the price `κ₀` of a lent read, the constant `K` from below and `K'` of the result. -/
structure Big (B b : ℕ) (p : Par) (st : Stage) (κ₀ K K' : ℕ) : Prop where
  par : p.Ok ((2 * bits p.n) ^ b)
  /-- the starting trees of P5 have the arity `F` and so at most `B` levels: "All these are bounded constants"; `B` is fixed before `b` -/
  deep : p.n < p.F ^ B
  place : st.Ok p ((2 * bits p.n) ^ b)
  read : (2 * bits p.n) ^ b ≤ κ₀ ∧ κ₀ ≤ K
  up : (2 * bits p.n) ^ b * K ^ b ≤ K'

/-- A life of a group at the place `st` in a true history. -/
structure Setting (B : ℕ) (p : Par) (st : Stage) (κ₀ : ℕ) {A : Maker} (Z : Spec A) (W : Truth) (r : Script A) : Prop where
  truth : W.Ok B ∧ W.n = p.n
  right : r.Right Z W p.S κ₀
  rank : r.I.Rank W p st.top r.now

/-- **The induction hypothesis as a step uses it**, for all groups that a large crossing starts, large or small; nothing if the group has no large crossing (`Stage.Ok`). -/
structure Kids (B : ℕ) (p : Par) (st : Stage) (κ₀ K : ℕ) {A A' : Maker} (Z : Spec A) (Z' : Spec A') : Prop where
  high : ∀ k, st.high = some k → Holds B p (p.num k.2) k κ₀ K A Z
  low : ∀ k, st.low = some k → Holds B p (p.num k.2) k κ₀ K A' Z'

/-- The form of a fact about a group. -/
abbrev Goal (Φ : Step) := (N : Num) → (K : ℕ) → {A A' : Maker} → Spec A → Spec A' → Truth → Script (Φ.make N A A') → Prop

variable (B : ℕ) (Φ : Step) (Ψ : Sense Φ)

/-- **A part that uses the children**, with the constant `K`, and `facts` about the group itself, with the constant `K₁ ≥ K`. -/
def FromKids (facts goal : Goal Φ) : Prop :=
  ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K₁ K' : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script (Φ.make st.N A A')),
    Big B b p st κ₀ K₁ K' → K ≤ K₁ → Kids B p st κ₀ K Z Z' → Setting B p st κ₀ (Ψ.of st.N Z Z') W r → facts st.N K₁ Z Z' W r → goal st.N K' Z Z' W r

/-- **A part about one group**; the children are not mentioned. -/
def FromFacts (facts goal : Goal Φ) : Prop :=
  ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K₁ K' : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script (Φ.make st.N A A')),
    Big B b p st κ₀ K₁ K' → Setting B p st κ₀ (Ψ.of st.N Z Z') W r → facts st.N K₁ Z Z' W r → goal st.N K' Z Z' W r

/-- **T4 and D2.** -/
def FramePart : Prop := FromKids B Φ Ψ (fun _ _ _ _ _ _ _ _ => True) fun N K _ _ Z Z' W r => Frame Ψ N K Z Z' W r
/-- **B4, B5** with the sample. -/
def SmallPart : Prop := FromFacts B Φ Ψ (fun N K _ _ Z Z' W r => Frame Ψ N K Z Z' W r) fun N K _ _ Z Z' W r => SmallGoal Ψ N K Z Z' W r
/-- **D4**: high cells from their groups, in the interior those at the level `i + 1`. -/
def HighPart : Prop := FromKids B Φ Ψ (fun N K _ _ Z Z' W r => Frame Ψ N K Z Z' W r) fun N K _ _ Z Z' W r => HighGoal Ψ N K Z Z' W r
/-- **D5**: the low crossing from its groups at the same level. -/
def LowPart : Prop := FromKids B Φ Ψ (fun N K _ _ Z Z' W r => Frame Ψ N K Z Z' W r) fun N K _ _ Z Z' W r => LowGoal Ψ N K Z Z' W r
/-- **S2 with T5.** -/
def TestPart : Prop := FromFacts B Φ Ψ (fun N K _ _ Z Z' W r => Body Ψ N K Z Z' W r) fun N K _ _ Z Z' W r => TestGoal Ψ N K Z Z' W r
/-- **O3 for one group** and (24). -/
def CapturePart : Prop := FromFacts B Φ Ψ (fun N K _ _ Z Z' W r => Body Ψ N K Z Z' W r) fun N K _ _ Z Z' W r => CaptureGoal Ψ N K Z Z' W r
/-- **R2, R5, B5**, and O4 at a birth. -/
def SearchPart : Prop := FromFacts B Φ Ψ (fun N K _ _ Z Z' W r => Body Ψ N K Z Z' W r ∧ CaptureGoal Ψ N K Z Z' W r) fun N K _ _ Z Z' W r => SearchGoal Ψ N K Z Z' W r ∧ NameDues Ψ N K Z Z' W r
/-- **P2, P3** with H, R3 and S5. -/
def DeskPart : Prop := FromFacts B Φ Ψ (fun N K _ _ Z Z' W r => Body Ψ N K Z Z' W r ∧ TestGoal Ψ N K Z Z' W r ∧ SearchGoal Ψ N K Z Z' W r) fun N K _ _ Z Z' W r => DeskGoal Ψ N K Z Z' W r
/-- **E1, E2.** -/
def DoorPart : Prop := FromFacts B Φ Ψ (fun N K _ _ Z Z' W r => Body Ψ N K Z Z' W r) fun N K _ _ Z Z' W r => DoorGoal Ψ N K Z Z' W r
/-- Every step is in the bill. -/
def HonestPart : Prop := FromFacts B Φ Ψ (fun N K _ _ Z Z' W r => Frame Ψ N K Z Z' W r) fun N K _ _ Z Z' W r => Honest Ψ N K Z Z' W r
/-- **D6**: births, retirements and events, from the bounds for the accounts. -/
def WorkPart : Prop := FromFacts B Φ Ψ (fun N K _ _ Z Z' W r => Body Ψ N K Z Z' W r ∧ NameDues Ψ N K Z Z' W r ∧ Honest Ψ N K Z Z' W r) fun N K _ _ Z Z' W r => WorkGoal Ψ N K Z Z' W r

/-- **All parts of the step.** -/
structure Parts : Prop where
  frame : FramePart B Φ Ψ
  small : SmallPart B Φ Ψ
  high : HighPart B Φ Ψ
  low : LowPart B Φ Ψ
  test : TestPart B Φ Ψ
  capture : CapturePart B Φ Ψ
  search : SearchPart B Φ Ψ
  desk : DeskPart B Φ Ψ
  door : DoorPart B Φ Ψ
  honest : HonestPart B Φ Ψ
  work : WorkPart B Φ Ψ

end RangeLIS.Curve.Ind
