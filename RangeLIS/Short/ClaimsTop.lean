import RangeLIS.Short.ClaimsParts

/-!
# Short proof, contract 6: the outermost group, its saves, and queries

**Paper:** `sec:periods`, `sec:epochs`, `lem:query`, `lem:structure-time`.

| words of the text | here |
|---|---|
| "A save takes place … after every `D` events in the grid, for the whole structure at the same date" | `rootCmds`: after each `D`-th event of an epoch the commands `finish` (lines 1, 3, 4) and `renew` (lines 5 to 8), at the date of this event |
| "`D = g² R`", "`R = ⌈n/S²⌉`" | `periodOf` |
| the outermost group in its epoch, until `m` events | `rootLife` |
| "Selectors on level 0"; "We keep the finished helpers of both leg calculations for the periods since then" | `Asker`: what a program for queries keeps beside the group; it sees the state of the group before and after each command |
| the whole program | `rootOf`; here every line is written |
| lem:query | `QueryOk`: the only thing about the outermost level that is not proved from the claims of the group (`PlanRoot.lean`) |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Truth Place Seed rootPlace)
open RangeLIS.Curve.Above (aboveR)
open RangeLIS.Curve.Text (L)
open Steps

/-- `D = g² ⌈n/S²⌉`. -/
def periodOf (g S n : ℕ) : ℕ := g ^ 2 * ((n + S ^ 2 - 1) / S ^ 2)

/-- The commands for the event `i + 1` of an epoch that begins at the date `e`. -/
def rootStep (D e i : ℕ) (v : Ev) : List (ℕ × Cmd) :=
  (e + i + 1, .event v) :: if (i + 1) % D = 0 then [(e + i + 1, .finish), (e + i + 1, .renew)] else []

/-- The commands of the first `m` events. -/
def rootCmds (es : List Ev) (D e : ℕ) : ℕ → List (ℕ × Cmd)
  | 0 => []
  | i + 1 => rootCmds es D e i ++ match es[e + i]? with
    | some v => rootStep D e i v
    | none => []

/-- What is given to the outermost group. -/
def rootGiven (N : Nums) (sd : Seed) (I : Place) (Z : List PaperText.Below.Pt) : Given := ⟨N, sd, I, Z, [], 0, 0, 0⟩

/-- **The life of the outermost group** in the epoch that begins at the date `e`, until its event `m`. -/
noncomputable def rootLife (N : Nums) (W : Truth) (D e m : ℕ) : Life := ⟨rootGiven N W.seed (rootPlace W e) (ptsOf W (rootPlace W e) e), rootCmds W.es D e m, e + m⟩

/-- **A program for queries beside a group.** `act q s s' d c`: the group has gone from `s` to `s'` with the command `c`. -/
structure Asker (A : GMaker) where
  State : Type
  birth : Given → A.State → Steps State
  act : State → A.State → A.State → ℕ → Cmd → Steps State
  ask : State → A.State → ℤ → ℤ → Steps ℤ

namespace Life
variable (r : Life) {A : GMaker} (Q : Asker A)

def qplay : ℕ → Q.State
  | 0 => (Q.birth r.G (r.gplay A 0)).val
  | k + 1 => match r.cs[k]? with
    | some c => (Q.act (qplay k) (r.gplay A k) (r.gplay A (k + 1)) c.1 c.2).val
    | none => qplay k

def qprice (k : ℕ) : ℕ := match r.cs[k]? with
  | some c => (Q.act (r.qplay Q k) (r.gplay A k) (r.gplay A (k + 1)) c.1 c.2).cost
  | none => 0
end Life

/-- One command for the group and for the queries. -/
def bothT (A : GMaker) (Q : Asker A) (s : A.State × Q.State) (d : ℕ) (c : Cmd) : Steps (A.State × Q.State) := do
  let s' ← A.act s.1 d c
  let q ← Q.act s.2 s.1 s'.1 d c
  return (s'.1, q)

/-- **The outermost program.**  Its state: the group, the queries, `D`, and the number of events since the last save. -/
def rootOf (A : GMaker) (Q : Asker A) (N : Nums) : Outer where
  State := (A.State × Q.State) × ℕ × ℕ
  birth sd I Z := do
    tick
    let s ← A.birth (rootGiven N sd I Z)
    let q ← Q.birth (rootGiven N sd I Z) s
    return ((s, q), periodOf N.g N.S I.e.toNat, 0)
  event s d v := do
    tick
    let t ← bothT A Q s.1 d (.event v)
    if s.2.2 + 1 = s.2.1 then
      let t ← bothT A Q t d .finish
      let t ← bothT A Q t d .renew
      return (t, s.2.1, 0)
    else return (t, s.2.1, s.2.2 + 1)
  ask s x z := Q.ask s.1.2 s.1.1 x z

/-- **lem:query, with the selectors on level 0**, for any group: in the epoch from the date `e`, after `m ≤ E = S R` events.
"A query takes `≤ K (√(n/S) + g⁴ R)` time. The selectors do not change the bounds of lem:structure-time, lem:units." -/
def QueryOk (Q : (A : GMaker) → Asker A) : Prop := ∀ b a, ∃ κ, ∀ n H K K', 2 ≤ n → 1 ≤ K → K * K * L n ^ κ ≤ K' → ∀ A : GMaker, GroupClaims ⟨b, n, H⟩ (L n ^ a) K H A →
  ∀ S g, Sizes g H n S → ∀ W : Truth, W.Ok b → W.n = n → ∀ e, e + S * aboveR n S ≤ W.es.length → ∀ m ≤ S * aboveR n S,
    let r := rootLife ⟨S, g, H⟩ W (periodOf g S n) e m
    ((Q A).birth r.G (r.gplay A 0)).cost ≤ K' * n ∧ ∑ k ∈ Finset.range r.cs.length, r.qprice (Q A) k ≤ K' * (m * S) ∧
      ∀ x z : ℤ, 0 ≤ x → x ≤ z → z ≤ n → let q := (Q A).ask (r.qplay (Q A) r.cs.length) (r.gplay A r.cs.length) x z
        q.val = (rootPlace W 0).score W (e + m) x z ∧ q.cost ≤ K' * askN g n S

end RangeLIS.Short
