import RangeLIS.Curve.QNetDefs
import RangeLIS.Curve.SPatchGood

/-!
# P6 and (17), second row: physical sources — the statements

**Paper:** `lem:row-screen`, `cor:row-long`.

| text | here |
|---|---|
| "Suppose the exterior difference is a sum of `≲ a` masks"; "For a physical leg the exterior mask hypothesis is paper 2, event-mask" | `NetSetting.masks`; proved for a sequence of events: `NetMasks` |
| "Enumerate these group roles from event logs. Their number and total event count are `≲ a` by P5" | `TouchedCount`: both are at most `h · #log`, by `Net.Good.few` |
| "This costs at most two boxes per role" | the term `2 · #touched` of the flags |
| "so receives its **own** event count for flags" | `NR r`: the failures of the raw test of `r`; `c r` events in its slab |
| "Thus every remaining box has exactly the same ordered set of touched roles for every source it contains"; "This first factor satisfies S1 by cut Monge, also at a zero-length suffix. With no relevant touched role the difference is zero" | in the proof of `NetScreenGood` |
| (17), second row, for boxes; "On two arbitrary dates the **final** screen flags `≲ a`" | `NetScreenGood`, `NetPrice` |
| (17) for points | `DateGood` (`QRowDefs.lean`) with this screen |

**Proofs**: `net_screen_good`, `netMasks`, `netPrice` in `QNetPrice.lean`, `touchedCount` in `QNetLists.lean`.
**What is a hypothesis here**: P5 at the two dates (`Net.Good`, `PathGood`, `AtGood`), and the raw test of every touched role.  `QNestGood.lean` takes P5 and has only the services and the raw tests of the roles left; `QNestTest.lean` takes the raw test from T5 (`GroupTestGood`).
**Prices.**  `κp + m κt`, the price of a path and of its places, multiplies the compressed list only (`F + 1`), never the number of boxes.  Every touched role is called once: `Σ τ r` is a sum over the touched roles only.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Net

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.PaperText.Below
open DynLIS.CubeOuter (Price lg)

variable {ν : Type} [Inhabited ν]

/-- The raw transfer of the slab of `r` at the two dates, as a factor of S2. -/
def slabOf (N : Net) (P : Bool → Finset PaperText.Below.Pt) (r : Role) : Factor := ⟨fun x j => N.d ≤ x ∧ x ≤ j ∧ j ≤ N.e, fun s x j => (tr (P s) r.x r.y x j : ℤ)⟩

/-- The touched roles. -/
def touched (N : Net) (log : List ℤ) : List Role := N.roles.filter fun r => log.any fun c => decide (r.Holds c)

/-- What is assumed.  `P s`: the points at the two dates; `Note s r x j c`: `c` is a right note for the edge `(x, j)` of the role `r` at the date `s`. -/
structure NetSetting (N : Net) (P : Bool → Finset PaperText.Below.Pt) (Note : Bool → Role → ℤ → ℤ → ν → Prop) (W : Tools ν) (h m κ κp κt ρp K n e e' : ℕ) (NR τ : Role → ℕ) : Prop where
  net : N.Good h m
  one : ∀ s, OneEach (P s)
  path : ∀ s, N.PathGood (P s) (Note s) (W.path s) κp ρp
  low : ∀ i, N.a ≤ i → i ≤ N.n₁ → (W.low i).val = (N.v i).2 ∧ (W.low i).cost ≤ κ
  at_ : N.AtGood W.at_ h κ
  /-- the event log: outside of its slots the two dates have the same points with a label, after the first source and up to the last cut -/
  log : (W.log.cost ≤ κ * (W.log.val.length + 1)) ∧ ∀ c y, (N.v N.n₁).1 < c → c ≤ N.z → N.d < y → y ≤ N.e → c ∉ W.log.val → ((c, y) ∈ P false ↔ (c, y) ∈ P true)
  raw : ∀ r ∈ N.touched W.log.val, TestGood (fun _ => N.slabOf P r) (fun _ s => Note s r) 0 (W.raw r) (NR r) κt (τ r)
  masks : Masks N.shape K (gap fun s => N.last (P s))
  size : h * W.log.val.length ≤ n
  names : N.n₁ - N.a + 1 ≤ 2 ^ e ∧ e ≤ lg n + 2
  axes : 2 * (N.n₁ - N.a) + 2 * (N.e - N.d) + 1 ≤ 2 ^ e' ∧ e' ≤ lg n + 3

/-- **(17), second row, for boxes of differences between two dates.** -/
def NetScreenGood (Q : Price) : Prop := ∀ (ν : Type) [Inhabited ν] (N : Net) (P : Bool → Finset PaperText.Below.Pt) (Note : Bool → Role → ℤ → ℤ → ν → Prop) (W : Tools ν) (h m κ κp κt ρp K n e e' : ℕ) (NR τ : Role → ℕ),
  N.a ≤ N.n₁ → NetSetting N P Note W h m κ κp κt ρp K n e e' NR τ →
  let T := N.touched W.log.val
  let F := (T.map NR).sum + 2 * T.length + 2 * K
  let ρ := Q.unit n 0 * ((F + 1) * (κp + (m + 1) * (κt + κ + 1)) + ρp + (T.map τ).sum + (κ + 1) * ((h + 1) * (W.log.val.length + 1)))
  (netScreenT W e e').Good (rect N.shape N.d) (wide N.shape (gap fun s => N.last (P s))) (Q.unit n 0) F ρ ∧ (netScreenT W e e').Good N.shape (gap fun s => N.last (P s)) (Q.unit n 0) F ρ

/-- "Their number and total event count are `≲ a` by P5". -/
def TouchedCount : Prop := ∀ (N : Net) (h m : ℕ) (log : List ℤ), N.Good h m → (N.touched log).length ≤ h * log.length ∧ ((N.touched log).map fun r => log.countP fun c => decide (r.Holds c)).sum ≤ h * log.length

/-- **The exterior masks for a sequence of events**: one for each event on the labels, after the first source and up to the last cut. -/
def NetMasks : Prop := ∀ (N : Net) (h m : ℕ) (P : Finset PaperText.Below.Pt) (es : List Ev), N.Good h m → OneEach P → OkRun P es →
  Masks N.shape (es.countP fun e => decide (Ev.InBox (N.v N.n₁).1 N.z N.d N.e e)) (gap fun s => N.last (if s then runEv P es else P))

/-- **(17), second row, the numbers.**  `B = 1 + g + F`; `a` events between the dates, at most `D` in the period; `c r` of them on the role `r`, whose raw test has the allowance `PR r`; `SP` is the sum of the allowances in (16). -/
def NetPrice : Prop := ∀ (U X h B D a K m κ κp κt ρp SP : ℕ) (T : List Role) (NR τ c PR : Role → ℕ), 1 ≤ U → 1 ≤ X → 1 ≤ h → a ≤ D → K ≤ a → m + 1 ≤ B → κ + 1 ≤ U → κt + 1 ≤ U * X →
  κp ≤ U * (X * B) → ρp ≤ U * (X * (B * (D + 1)) + SP) → T.length ≤ h * a → (T.map c).sum ≤ h * a → (∀ r ∈ T, NR r ≤ X * c r ∧ τ r ≤ U * (X * (c r + 1) + PR r)) →
  let F := (T.map NR).sum + 2 * T.length + 2 * K
  F ≤ 5 * X * (h * a) ∧
    U * ((F + 1) * (κp + (m + 1) * (κt + κ + 1)) + ρp + (T.map τ).sum + (κ + 1) * ((h + 1) * (a + 1))) ≤ 40 * U ^ 2 * X ^ 2 * h * (B * (D + 1)) + U ^ 2 * (SP + (T.map PR).sum)

end RangeLIS.Curve.Net
