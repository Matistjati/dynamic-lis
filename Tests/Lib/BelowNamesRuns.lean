module

public import Tests.Lib.BelowNamesPlay
public meta import Tests.Lib.BelowNamesPlay

/-! # Part 7, the names: the long sequences themselves (`BelowNamesPlay.lean` says what they are; used by `Tests/BelowNames.lean`, `Tests/BelowNamesLong.lean`) -/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece.Cases

open Steps WaveLIS Store Sel

/-- `lives` installations, in each `len` steps with at most `life` edits. -/
def long (O : Ops) (w : World) (lives life len seed : ℕ) (c₀ : Count) : Report := Id.run do
  let q := w.q
  let I := w.ink
  let b := q.b.toNat
  let N := w.F.size
  let mut c := c₀
  let mut D : Dice := ⟨seed * 31 + 5⟩
  let mut Z := w.Z
  let mut n := 0
  for _ in [0:lives] do
    let P := partOf q Z
    if !covered q P Z then return ⟨bump c "sequence ends: no certificate at an installation", n, none⟩
    let H₀ := table b Z
    let r := (O.build q I Z).val
    let s := r.1
    let marks := marksOf s
    if P.any fun x => x.1.kind = .high then c := bump c "life with a high term"
    let fresh := fun i : ℕ => (⟨i, (w.lo.getD i 0).toNat, w.F.getD i #[], (O.name q I s i).val⟩ : Live)
    let mut g := r.2
    let mut H := H₀
    let mut xs := (List.range N).map fresh
    let mut hist : Array (Ticket QS QL × Bool × Geo QS QL × Array (Array ℤ)) := #[]
    let mut gone : List Point := []
    let (x₀, D₁) := D.roll (q.x₁.toNat - 1)
    D := D₁
    for x in xs do
      if !rightAt O q I s g H x then return ⟨c, n, some (n, "fresh name")⟩
    let mut age := 0
    for _ in [0:len] do
      n := n + 1
      let (k, D₁) := D.roll 8
      D := D₁
      if k < 4 ∧ age < life then
        let (dx, D₁) := D.roll 3
        let (dy, D₂) := D₁.roll 4
        D := D₂
        let col : ℤ := x₀ + 1 + (dx : ℤ)
        let row : ℤ := x₀ + dy
        -- in one of three edits the point that went last comes back, if there is one
        let (back, D₁) := D.roll 3
        D := D₁
        let w₀ := if back = 0 then gone.head?.getD (col, row) else (col, row)
        let old := Z.find? fun z => z.1 == w₀.1
        let z := old.getD w₀
        let up := old.isNone
        if z.2 < 1 ∨ q.b < z.2 ∨ q.x₁ < z.1 ∨ (up ∧ Z.any fun p => p.2 == z.2) then continue
        let Z' := flip Z z up
        if !covered q P Z' then c := bump c "edit: left out, it breaks the certificate"; continue
        let H' := table b Z'
        let r := (O.edit q s g z up).val
        age := age + 1
        if up ∧ gone.contains z then c := bump c "edit: a point returns"
        if marks.contains z then c := bump c (if up then "edit: a mark returns" else "edit: a mark goes")
        gone := if up then gone.filter (· ≠ z) else z :: gone
        let mut ys := []
        for x in xs do
          let a := (O.apply q I s r.2 x.v).val
          let y := { x with v := a.1 }
          let l := (Piece.repairAll quick q I s r.2 x.v r.2.ts x.v.t).val.2.filter fun e => decide (e.2.1 ≤ e.2.2)
          c := bump c (if a.2.1 ≤ a.2.2 then "ticket: outputs change" else if l.isEmpty then "ticket: nothing changes" else "ticket: terms change, no output does")
          if 1 < l.length then c := bump c "ticket: several terms change"
          if !saysRight q up a.2 H H' x.β x.β x.lo then return ⟨c, n, some (n, "changes reported by a ticket")⟩
          if !rightAt O q I s r.1 H' y then return ⟨c, n, some (n, "outputs after a ticket")⟩
          c := (seen q s H₀ H' (w.F.getD x.i #[]) y).foldl bump c
          ys := y :: ys
        hist := hist.push (r.2, up, r.1, H')
        xs := ys.reverse; g := r.1; H := H'; Z := Z'
      else if k < 7 then
        let (i, D₁) := D.roll N
        let (e, D₂) := D₁.roll 6
        let (l, D₃) := D₂.roll 4
        let (u, D₄) := D₃.roll 2
        let (far, D₅) := D₄.roll 4
        D := D₅
        let some x := xs[i]? | continue
        let c' : ℤ := (if far = 0 then x.lo else x₀) + (e : ℤ) - 2
        let d' : ℤ := c' + l - (if l = 3 then 4 else 0) + (if far = 1 then 3 else 0)
        let up := u = 0
        let β : Tab := x.β.mapIdx fun t y => y + if c' ≤ (t : ℤ) ∧ (t : ℤ) ≤ d' then sign up else 0
        let a := (O.shift q I s g x.v up c' d').val
        let y := { x with β := β, v := a.1 }
        if d' < c' then c := bump c "shift: empty"
        else
          let ends := s.p.entries.map fun e => let f := max (x.lo : ℤ) e.term.l; (decide (f < c' ∧ c' ≤ e.term.h), decide (f < d' + 1 ∧ d' + 1 ≤ e.term.h))
          if ends.any fun e => e.1 && e.2 then c := bump c "shift: both ends inside one term"
          if (ends.any fun e => e.1 && !e.2) && ends.any fun e => !e.1 && e.2 then c := bump c "shift: two terms, one end each"
          if c' ≤ x.lo ∧ (x.lo : ℤ) ≤ d' then c := bump c "shift: has the first site"
          if c' = d' then c := bump c "shift: one site"
          c := bump c (if a.2.1 ≤ a.2.2 then "shift: outputs change" else "shift: no output changes")
        if !saysRight q up a.2 H H x.β β x.lo then return ⟨c, n, some (n, "changes reported by a shift")⟩
        if !rightAt O q I s g H y then return ⟨c, n, some (n, "outputs after a shift")⟩
        c := (seen q s H₀ H (w.F.getD x.i #[]) y).foldl bump c
        xs := xs.set i y
      else
        -- a name dies, is born again from the installation, and gets all tickets one after the other
        let (i, D₁) := D.roll N
        D := D₁
        let mut y := fresh i
        let mut H₁ := H₀
        for (t, up, g', H') in hist do
          let a := (O.apply q I s t y.v).val
          if !saysRight q up a.2 H₁ H' y.β y.β y.lo then return ⟨c, n, some (n, "changes of an old ticket")⟩
          y := { y with v := a.1 }
          if !rightAt O q I s g' H' y then return ⟨c, n, some (n, "outputs after an old ticket")⟩
          H₁ := H'
          c := bump c "birth: an old ticket is used"
        xs := xs.set i y
  return ⟨c, n, none⟩

def need (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError s!"FAILED: {msg}"

/-- `cols N T B d`, `lives life len`, seeds: worlds with the right operations. Fails at a wrong output. -/
def runLong (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) (c : Count) : IO Count := do
  let (cols, N, T, B, d, lives, life, len, seeds) := x
  let mut c := c
  let mut n := 0
  for i in seeds do
    let r := long (pieceOps quick) (close cols N T B d i) lives life len i c
    c := r.c; n := n + r.steps
    if let some b := r.bad then throw <| IO.userError s!"FAILED: WRONG in {cols} columns, seed {i}: {b}"
  IO.println s!"{cols} columns, {N} names, T = {T}, B = {B}, {d} words, {lives} lives of {len} steps with at most {life} edits, {seeds.length} worlds: {n} steps, 0 wrong"
  return c

/-- All settings. Fails also if one of the cases `must` did not occur. -/
def runAll (xs : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ)) (must : List String) : IO Unit := do
  let mut c : Count := []
  for x in xs do c ← runLong x c
  for x in c.toArray.qsort (fun a b => a.1 < b.1) do IO.println s!"    {x.1}: {x.2}"
  for s in must do need (c.any (·.1 == s)) s!"did not occur: {s}"

/-- The first world and step where a wrong variant is noticed. Fails if it is not. -/
def caught (label : String) (O : Ops) (seeds : List ℕ) (shapes : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(5, 2, 1, 2, 5, 3, 1, 12), (8, 2, 1, 2, 5, 2, 1, 10), (10, 2, 2, 2, 5, 1, 2, 12)]) :
    IO Unit := do
  for (cols, N, T, B, d, lives, life, len) in shapes do
    for i in seeds do
      match (long O (close cols N T B d i) lives life len i []).bad with
      | some b => IO.println s!"noticed: {label} -- {cols} columns, world {i}, step {b.1}, {b.2}"; return
      | none => pure ()
  throw <| IO.userError s!"NOT NOTICED: {label}"

end RangeLIS.BelowHalf.Piece.Cases
