import Tests.Short.QueryToys

/-!
# A cost check of the program of lem:query that can fail

Counted runs of the real `theAsker` on a toy group with high terms (`highToy`), whose view has prices (`dearV`: a term `1 +` its layers, a list its length, a read 1).  Each command and each question is compared with a bound of its own, made from the lines of the program; nothing is fitted.
* **event**: one step.
* **save**: one look at each name; selectors are built only for terms that are new, and for all terms only if `ℓ_* = ⌈√(n/S)⌉` events have happened since the last time.  The driver keeps this count by itself.
* **question**: the names that end at `z`, up to the one term of the pair; its record; its layers in the finished periods since the last building, of which the driver knows the number `H`; for each layer of *this* term either all of its at most `ℓ_*` pivots, or two searches for the runs of the change and one question to the selector for each part.
**Prices of library calls are measured, not fitted**: `buildT` (one call for each layer), `partT`, one line for the screens.

The mutants are in `QueryCostMutants.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query.CostTest

open Steps Toy Test
open RangeLIS.PaperText.Below (Ev)
open Pass (Term)
open RangeLIS.Curve (Screen Line linesT sumScreen)
open RangeLIS.Curve.Low (addScreen)
open RangeLIS.Curve.Rates (Selector buildT partT)
open RangeLIS.Curve.Text (L)

/-! ### A view with prices -/

def pay (n : ℕ) : Steps Unit := match n with
  | 0 => return ()
  | n + 1 => ⟨(), n + 1⟩
def paid {α : Type} (n : ℕ) (x : Steps α) : Steps α := do
  let _ ← pay n
  x
def dearS (s : Side) : Side := ⟨fun x z => paid 1 (s.old x z), fun x z => paid 1 (s.new x z), ⟨fun l => paid (l.length + 1) (s.diff.points l), fun l => paid (l.length + 1) (s.diff.test l)⟩, fun b => paid 1 (s.flat b)⟩
def dearT (τ : TermView) : TermView := { τ with body := match τ.body with
  | .ord s => .ord (dearS s)
  | .high ls => .high (ls.map fun l => ⟨l.ps, dearS l.fst, dearS l.snd⟩) }
def names (l : Steps (List ℕ)) : Steps (List ℕ) := do
  let l ← l
  let _ ← pay (l.length + 1)
  return l
def dearV (V : GView) : GView := { V with
  all := names V.all
  term := fun j => do
    let τ ← V.term j
    let _ ← pay (1 + (layersOf τ).length)
    return τ.map dearT
  ends := fun z => names (V.ends z) }
def toy (depth : ℕ) : GMaker := { highToy depth with view := fun s => dearV ((highToy depth).view s) }

/-! ### The bounds -/

def key (n : ℕ) : ℕ := 2 * L n + 1

/-- `laysT`: the selectors of all layers. -/
def selectorsB (ℓ : ℕ) (t : Term) (ls : List LayerView) : ℕ := 1 + (ls.map fun l => 1 + (buildT ℓ (legsOf l) (geoOf t l.W)).cost).sum

/-- One pass over the names; `due`: all high terms get new selectors. -/
def scanB (n ℓ : ℕ) (due : Bool) (V V' : GView) : ℕ :=
  let js := V'.all.val
  V'.all.cost + 1 + (js.map fun j => 1 + (V'.term j).cost + (V.term j).cost + match (V'.term j).val with
    | some ⟨t, _, .high ls, _, _, _⟩ => if due || !V.all.val.contains j then selectorsB ℓ t ls + key n else 0
    | _ => 0).sum

/-- The number of runs of a function on `1 … W`. -/
def runsOf (f : ℤ → ℤ) (W : ℕ) : ℕ := 1 + ((ints 1 (W - 1)).filter fun p => f p ≠ f (p + 1)).length

/-- `linesT` for one line whose values have `r` runs: on each level at most `2 r` parts, for each one point and one box; after `lg W + 1` halvings there are no parts, and one of the `d` levels costs 8. -/
def linesB (Q : Screen) (d r : ℕ) (s : Line) : ℕ := min d (Nat.log 2 (s.r - s.l + 1).toNat + 2) * (2 * r * ((Q.points [(s.l, s.x)]).cost + (Q.test [s.box]).cost + 8)) + 8 * d + 1

/-- One layer of the term of the pair; `H`: the same layer in the finished periods. -/
def layerB (n ℓ : ℕ) (t : Term) (l : LayerView) (b : LayerView × Selector) (H : List LayerView) (x z : ℤ) : ℕ :=
  let W := l.ps.size
  1 + 2 * (H.length + 1) + if W ≤ ℓ then (W + 1) + 2 * (W + 1) + 2 * (W + 1) + 4 * W + 1 else
    let d := 2 * L n
    let one := fun (s : LayerView → Side) (turn : Bool) (y : ℤ) =>
      let F := addScreen (sumScreen (H.map fun h => (s h).flat)) (s l).diff
      let F := if turn then F.turn else F
      let r := runsOf (fun p => (F.points [(p, y)]).val.headD 0) W
      (r, linesB F d r ⟨1, W, y⟩)
    let P := one LayerView.fst true x
    let Q := one LayerView.snd false z
    let part := fun (a c : ℤ) => (partT (legsOf b.1) (geoOf t b.1.W) b.2 x z a c).cost
    let price := max (part 1 W) (max (part 1 (W / 2)) (max (part (W / 2 + 1) W) (part (W / 4 + 1) (3 * W / 4))))
    2 * (H.length + 1) + P.2 + Q.2 + (P.1 + Q.1) * (price + 1) + 1

/-- A question; `H`: the finished periods since all selectors were built, as the driver has counted them. -/
def askB {σ : Type} (view : σ → GView) (q : St σ) (ℓ H : ℕ) (V : GView) (x z : ℤ) : ℕ :=
  let js := (V.ends z).val
  let here := js.find? fun j => match (V.term j).val with
    | some τ => decide (τ.box.X₀ ≤ x ∧ x ≤ τ.box.X₁)
    | none => false
  1 + (V.ends z).cost + 1 + (js.map fun j => 1 + (V.term j).cost).sum + match here with
    | none => 0
    | some j => match (V.term j).val with
      | some ⟨t, _, .high ls, _, _, _⟩ => match (q.tab.getT (2 * L q.n) (corner q.n t)).val with
        | none => key q.n
        | some r =>
          let h := q.count - r.born
          let old := (gatherT view j h q.hist).val
          key q.n + 1 + H * (1 + (V.term j).cost) + 1 + if H < h then 0 else
            (((ls.zip r.lays).zipIdx).map fun y => layerB q.n ℓ t y.1.1 y.1.2 (old.map fun l => l.getD y.2 y.1.1) x z).sum
      | _ => 3

/-! ### The run -/

structure Bill where
  cmds : ℕ := 0
  asks : ℕ := 0
  refused : ℕ := 0
  /-- largest excess of an event, of a save, of a question -/
  event : ℕ := 0
  save : ℕ := 0
  ask : ℕ := 0
  shareSave : ℕ := 0
  shareAsk : ℕ := 0
  /-- saves with all selectors anew, saves with new terms only, questions to large and to small layers, most finished periods at a question -/
  due : ℕ := 0
  fresh : ℕ := 0
  large : ℕ := 0
  small : ℕ := 0
  hist : ℕ := 0

def Bill.show (q : Bill) : String := s!"{q.cmds} commands, {q.asks} questions, {q.refused} refused; worst excess: event {q.event}, save {q.save}, question {q.ask}; at most {q.shareSave} %, {q.shareAsk} % of the bound; {q.due} saves with all selectors anew, {q.fresh} new terms; layers asked: {q.large} large, {q.small} small; up to {q.hist} periods"

/-- More work after a command, and with a question; `all`: the states after all saves of the life. -/
structure More where
  act : (ℓ : ℕ) → {σ : Type} → (view : σ → GView) → St σ → σ → Cmd → Steps Unit := fun _ _ _ _ _ _ => return ()
  ask : (ℓ : ℕ) → {σ : Type} → (view : σ → GView) → St σ → (all : List σ) → σ → ℤ → ℤ → Steps Unit := fun _ _ _ _ _ _ _ _ => return ()

/-- `m` events with a save after each `D`-th one; after each command some questions. -/
def bill (w : More) (depth n S D m seed : ℕ) : Bill := Id.run do
  let A := toy depth
  let Q := theAsker A
  let X := n
  let mut s := next (next (seed * 7919 + 1))
  let mut now : List PaperText.Below.Pt := (List.range X).filterMap fun i => if i % 5 = 3 then none else some (((i + 1 : ℕ) : ℤ), ((i * 5 % n + 1 : ℕ) : ℤ))
  let G : Given := ⟨⟨S, 2, 3⟩, ⟨X, n, #[]⟩, ⟨false, 0, X, 0, n, 0⟩, now, [], 0, 0, 0⟩
  let ℓ := ((List.range (n + 1)).find? fun k => 1 ≤ k ∧ n ≤ k * k * S).getD n
  let mut g : A.State := (A.birth G).val
  let mut q : Q.State := (Q.birth G g).val
  let mut all : List A.State := []
  let mut cnt := 0
  let mut H := 0
  let mut b : Bill := {}
  for i in List.range m do
    s := next s
    let slot : ℤ := 1 + (draw s X : ℕ)
    s := next s
    let h : ℤ := 1 + (draw s n : ℕ)
    let v : Ev := match now.find? fun c => c.1 = slot with
      | some c => ⟨c, false⟩
      | none => match now.find? fun c => c.2 = h with
        | some c => ⟨c, false⟩
        | none => ⟨(slot, h), true⟩
    now := put now v
    for c in Cmd.event v :: if (i + 1) % D = 0 then [.finish, .renew] else [] do
      let g' : A.State := (A.act g (i + 1) c).val.1
      let q₀ : St A.State := q
      let r : Steps (St A.State) := Q.act q g g' (i + 1) c
      let extra := (w.act ℓ A.view r.val g' c).cost
      let due := c.isRenew && decide (ℓ ≤ cnt)
      let B := match c with
        | .event _ => 1
        | _ => 1 + scanB n ℓ due (A.view g) (A.view g')
      let exc := r.cost + extra - B
      if c.event?.isSome then
        cnt := cnt + 1
        b := { b with event := max b.event exc }
      else
        b := { b with save := max b.save exc, shareSave := max b.shareSave (100 * (r.cost + extra) / B), fresh := b.fresh + ((A.view g').all.val.filter fun j => ¬ (A.view g).all.val.contains j).length }
      if c.isFinish then
        H := H + 1
        all := g' :: all
      if due then
        H := 0
        cnt := 0
      b := { b with cmds := b.cmds + 1, refused := b.refused + (if exc = 0 then 0 else 1), due := b.due + if due then 1 else 0 }
      g := g'
      q := r.val
      let q' : St A.State := q
      if q₀.n ≠ q'.n then b := { b with refused := b.refused + 1 }
      for k in List.range 3 do
        s := next s
        let z : ℤ := if k = 0 then n else (n / 2 + draw s (n / 2) : ℕ)
        s := next s
        let x : ℤ := if k = 0 then 0 else if k = 1 then (draw s (n / 2) : ℕ) else max 0 (z - 1 - (draw s 3 : ℕ))
        let r := Q.ask q g x z
        let cost := r.cost + (w.ask ℓ A.view q' all g x z).cost
        let B := askB A.view q' ℓ H (A.view g) x z
        let lays := match (((A.view g).ends z).val.filterMap fun j => ((A.view g).term j).val).find? fun τ => decide (τ.box.X₀ ≤ x ∧ x ≤ τ.box.X₁) with
          | some τ => layersOf (some τ)
          | none => []
        b := { b with asks := b.asks + 1, refused := b.refused + (if cost ≤ B then 0 else 1), ask := max b.ask (cost - B), shareAsk := max b.shareAsk (100 * cost / B), hist := max b.hist H,
                      large := b.large + (lays.filter fun l => ℓ < l.ps.size).length, small := b.small + (lays.filter fun l => l.ps.size ≤ ℓ).length }
  return b

def accept (l : List Bill) : IO Unit := do
  for q in l do IO.println s!"right: {q.show}"
  if l.any fun q => q.refused ≠ 0 then throw (IO.userError "THE RIGHT PROGRAM IS REFUSED")
  let none := fun f : Bill → ℕ => (l.map f).sum = 0
  if none (·.due) ∨ none (·.fresh) ∨ none (·.large) ∨ none (·.small) ∨ none (·.hist) then throw (IO.userError "THE RUNS ARE VACUOUS")

#eval accept [bill {} 3 16 1 1 10 1, bill {} 4 32 2 1 12 2, bill {} 3 32 1 2 14 3]

end RangeLIS.Short.Query.CostTest
