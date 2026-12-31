import Tests.Curve.HonestTry

/-!
# The answers of the composed step against brute force (a test, not a part of the library)

**Paper:** `lem:setup`.

`answers`: the real programs on two levels (groups in the high and low cells of the root are composed steps again), with toy numbers.  After every event: all exterior questions `askT` at the present date and at one older date; with an outer family also `desk.frozen` and `desk.points` for all names and exits.
Toy numbers: bins of a small triangle `M = 3`, `S = 3`, quota 2; bins of a large crossing: low below `p / S` points; so a high pair has at its birth a longer chain than there are events before the closing.  `χ = 0, 1, …`: one layer for each rank.  These replace the density of the sample, which is only true for large `n`.
Planted errors `bad`: 1 stale score at an adoption; 2 the last group of a row of a high cell does not hear of a new family (4: no group does; 5: the root itself does not); 3 a low cell keeps the exits of the opening before.
-/

set_option autoImplicit false

set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp.Try

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (Ev innerT)
open RangeLIS.Curve.Top (noMaker)

/-! ### Toy numbers -/

def toySmall : SmallTool :=
  let T := Little.smallTool innerT
  { T with build := fun p => do
      let q := { Little.siteOf p.fx p.dom p.fx.sd.χ.toList with S := 3, M := 3 }
      let D ← RangeLIS.Curve.Few.quadBuildT innerT q p.D p.pts
      let es ← Little.itemsT D.tri.part []
      let U ← RangeLIS.BelowHalf.Store.Table.start D.tri.cells.lo D.tri.cells.hi
      let r ← Little.wrapsT q p.D D es U
      return (⟨q, D, r.1⟩, r.2) }

/-- `long`: a large generation lives for `p / 2` events (else `p / S`, the real rule), so that there are events after an adoption. -/
def longLog (long : Bool) : LogTool :=
  let T := toyLog 2
  { T with put := fun E x => do
      let y ← T.put E x
      let z : Logs.LogSt := y
      return if long then ({ z with gens := z.gens.map fun g => if g.g.dom.Small || g.seen > 0 then g else { g with quota := g.quota * z.fx.N.S / 2 } } : Logs.LogSt) else z }

def toyCut' (long : Bool) (q : Plot) : Steps (List (Box × Bool × List Point)) := do
  let μ := q.dom.c₁
  let below ← filterL (fun z : Point => decide (z.2 ≤ μ)) q.pts
  let above ← filterL (fun z : Point => decide (μ < z.2)) q.pts
  let L ← RangeLIS.BelowHalf.crossS 1 (if long then q.p / 2 else q.p / q.fx.N.S) q.dom.r₁ μ q.dom.c₂ below above
  let E ← RangeLIS.BelowHalf.entriesS q.pts 0 L
  mapL (fun e : RangeLIS.BelowHalf.Entry => (Logs.boxOf e.term, e.term.kind.isHigh, e.pts)) E

/-! ### Planted errors -/

variable {A A' : Maker}

/-- The newest version of a leg gets the scores of the one before. -/
def staleFlank (F : Tall.Flank A) : Tall.Flank A :=
  match (F.log.get F.log.size).val, (F.log.get (F.log.size - 1)).val with
  | some n, some o => { F with log := { F.log with tab := (F.log.tab.put F.log.size (n.1, { n.2 with prof := o.2.prof })).val } }
  | _, _ => F

def highBad (bad : ℕ) (A : Maker) : HighTool A :=
  { Tall.highTool A with event := fun fx D v x => do
      let y ← (Tall.highTool A).event fx D v x
      let y' : Tall.Cell A := y
      return if bad = 1 && y'.turned.isSome then ({ y' with lays := y'.lays.map fun l => { l with two := staleFlank l.two } } : Tall.Cell A) else y' }

def lowBad (bad : ℕ) (A : Maker) : LowTool A :=
  { Low.lowTool A with event := fun fx D v x => do
      let y ← (Low.lowTool A).event fx D v x
      let x' : Low.Cross A := x
      let y' : Low.Cross A := y
      return if bad ≠ 3 || y'.m = x'.m then y' else
        match (y'.opens.get ((y'.m : ℤ) - 1)).val, (y'.opens.get ((y'.m : ℤ) - 2)).val with
        | some n, some o => ({ y' with opens := (y'.opens.put ((y'.m : ℤ) - 1) { n with exit := o.exit }).val } : Low.Cross A)
        | _, _ => y' }

def toys (B bad : ℕ) (long : Bool := false) : Tools := ⟨longLog long, toySmall, toyCut' long, highBad bad, lowBad bad, Quest.names B, doorTool⟩

def numS (S : ℕ) : Num := ⟨S, 2, 2, 2, 2, 2, 2, 2, 2, 2⟩

/-- The groups below the root: `S = 6`, all their triangles are small. -/
def lower (B : ℕ) : Maker := composeMake (toys B 0) B (numS 6) noMaker noMaker

/-- The same; the last group of a row (all groups, if `all`) does not hear of a family after the first. -/
def deaf (B : ℕ) (all : Bool) : Maker :=
  let A := lower B
  { A with act := fun q s D c => match c with
    | .expose _ => if D > (GroupSt.fx (T := toys B 0) s).I.D₀ && (all || decide ((GroupSt.fx (T := toys B 0) s).I.b = (GroupSt.fx (T := toys B 0) s).sd.X)) then return s else A.act q s D c
    | _ => A.act q s D c }

/-! ### Counting -/

structure Tab where
  all : Array ℕ := Array.replicate 8 0
  wrong : Array ℕ := Array.replicate 8 0
  first : String := ""

def Tab.add (T : Tab) (k : ℕ) (ok : Bool) (msg : String) : Tab :=
  ⟨T.all.modify k (· + 1), if ok then T.wrong else T.wrong.modify k (· + 1), if ok || T.first ≠ "" then T.first else msg⟩

/-- 0 small flat, 1 small high, 2 high cell, 3 low cell at an opening, 4 low cell between openings (through artificial names). -/
def kindNo (S : TermKit) (t : ℕ) (o : Term × Rates.Kind) : ℕ := match o.2 with
  | .direct => 0
  | .few => 1
  | .high => 2
  | .low => if (S.last o.1 t).val < t then 4 else 3

def names5 : List String := ["small flat", "small high", "high cell", "low cell at an opening", "low cell through artificial names"]

def Tab.show (T : Tab) (s : String) : String :=
  s!"{s}: " ++ String.intercalate ", " (names5.zipIdx.map fun x => s!"{x.1} {T.all[x.2]!} (wrong {T.wrong[x.2]!})") ++ (if T.first = "" then "" else s!"\n  FIRST WRONG: {T.first}")

/-- One event; `near`: heights near the slot, so that long chains stay. -/
def drawNear (n : ℕ) (near : Bool) (Z : List Point) (st : StdGen) : Ev × StdGen := Id.run do
  let mut st := st
  for _ in [0 : 400] do
    let (s, a) := randNat st 1 n; let (d, b) := randNat a 0 4; let (h, c) := randNat b 1 n; st := c
    let y : ℤ := if near then (s : ℤ) + d - 2 else h
    match Z.find? fun c => decide (c.1 = (s : ℤ)) with
    | some c => return (⟨c, false⟩, st)
    | none => if 1 ≤ y ∧ y ≤ n ∧ Z.all fun c => decide (c.2 ≠ y) then return (⟨((s : ℤ), y), true⟩, st)
  return (⟨Z.headD (1, 1), false⟩, st)

/-- `true - frozen` for the name `i` on `x₀ … x₁`, by runs. -/
def runsOf (g : ℤ → ℤ) (x₀ x₁ : ℤ) : List Piece := Id.run do
  let mut L := []
  let mut s := x₀
  for k in [0 : (x₁ - x₀ + 1).toNat] do
    let x := x₀ + k
    if x = x₁ ∨ g (x + 1) ≠ g x then L := (s, x, g x) :: L; s := x + 1
  return L.reverse

/-! ### The run -/

/-- `two`: the first points are neighbours in the wrong order, so that every rank has two pivots.  `long`: long lives of the large generations, and no questions before the third event (also for `two`).
`m + 1` outer names with a new family after every `ex` events; no family if `ex = 0`. -/
def answers (S₀ n evs m ex bad seed : ℕ) (near long two : Bool) : IO Unit := do
  let B := 2
  let T := toys B bad long
  let A := if bad = 2 then deaf B false else if bad = 4 then deaf B true else lower B
  let M := composeMake T B { numS S₀ with D := 1 } A (lower B)
  let mut st := mkStdGen seed
  let mut Z : List Point := []
  if two then
    let (r, a) := randNat st 0 (n - 1); let (r', b) := randNat a 0 (n - 1); st := b
    Z := (List.range n).filterMap fun i => if i = r ∨ i = r' then none else some ((i + 1 : ℤ), if i % 2 = 0 then (i + 2 : ℤ) else (i : ℤ))
  else if near then
    let (r, a) := randNat st 0 5; st := a
    Z := (List.range n).filterMap fun i => if r < 3 && i % 8 = r + 2 then none else some ((i + 1 : ℤ), (i + 1 : ℤ))
  else for _ in [0 : 3 * n] do
    let (v, a) := drawNear n false Z st; st := a; if v.ins then Z := app v Z
  let mut O : List Point := []
  for _ in [0 : n / 2] do
    let (v, a) := draw n n (-n) O [] st; st := a; if v.ins then O := app v O
  let mut E : Array Ev := #[]
  let mut Zs : Array (List Point) := #[Z]
  for k in [0 : evs] do
    let (v, a) := drawNear n (near && k % 4 ≠ 3) Z st; st := a; Z := app v Z; E := E.push v; Zs := Zs.push Z
  let true_ : Array (Array (Array ℤ)) := Zs.map (tab n n)
  let H := true_.foldl (fun a t => max a (t[0]!)[n]!.toNat) 1
  let sd : Seed := ⟨n, n, (List.range H).toArray⟩
  let mut s := (M.birth sd ⟨false, 0, n, 0, n, 0⟩ Zs[0]!).val
  let mut door : Tab := {}
  let mut froz : Tab := {}
  let mut pnts : Tab := {}
  let mut turned := 0
  let mut fams : List (ℕ × List Point × Array (Array ℤ)) := []
  let mut outs : Array (Array (Array ℤ)) := #[]
  let mut q : Lent := ⟨0, m, fun i => return i, fun _ _ _ => return 0, fun _ _ _ => return 0⟩
  let t₀ ← IO.monoMsNow
  for D in [0 : evs + 1] do
    let note (w : String) : IO Unit := do
      let t ← IO.monoMsNow
      IO.eprintln s!"  {D} {w} {t - t₀} ms, high cells {((GroupSt.cells (T := T) s).toList.filter fun c => match c with | .inl (.inr _) => true | _ => false).length}, terms {(GroupSt.cells (T := T) s).size}"
    if D > 0 then
      s := (M.act q s D (.event E[D - 1]!)).val
      turned := turned + (GroupSt.cells (T := T) s).foldl (fun a c => match c with
        | .inl (.inr x) => if ((T.high A).kit.turned x).isSome then a + 1 else a
        | _ => a) 0
      if ex > 0 then
        let (v, a) := draw n n (-n) O [] st; st := a; O := app v O
    let f := tab n m O
    outs := outs.push f
    if ex > 0 && D % ex = 0 then
      let L := match fams.head? with
        | none => []
        | some y => (List.range (m + 1)).flatMap fun i => (List.range n).filterMap fun x' =>
            let x : ℤ := x' + 1
            let d := look f i x - look y.2.2 i x; let d' := look f i (x - 1) - look y.2.2 i (x - 1)
            if d ≠ d' then some ((i : ℤ), (x, (n : ℤ), d - d')) else none
      fams := (D, O, f) :: fams
      let F := fams.map fun y => (y.1, y.2.2, tab n m (y.2.1 ++ Zs[y.1]!))
      let get (b : Bool) (π : ℕ) (i x : ℤ) : ℤ := match F.find? fun y => decide (y.1 = π) with
        | none => 0
        | some y => look (if b then y.2.2 else y.2.1) i x
      q := ⟨0, m, fun i => return i, fun π i x => return get false π i x, fun π i x => return get true π i x⟩
      if bad ≠ 5 || D = 0 then s := (M.act q s D (.expose L)).val
    note "state"
    -- the exterior, now and at an older date
    let S := GroupSt.terms (T := T) s
    let (u, a) := randNat st 0 D; st := a
    for t in (if long || two then (if D < 3 then [] else [D]) else if u = D then [D] else [D, u]) do
      let Q := M.door s t
      for x in [0 : n + 1] do for j in [x : n + 1] do
        let w := look true_[t]! x j
        let v := (Rates.askT Q x j).val
        let o := (Q.find x j).val
        door := door.add (kindNo S t o) (decide (v = w)) s!"seed {seed}, now {D}, date {t}, x {x}, j {j}: answer {v}, true {w}, term {o.1.name} {(o.1.dom.r₁, o.1.dom.r₂, o.1.dom.c₁, o.1.dom.c₂)}, first points {Zs[0]!}, events {(E.toList.take D).map fun v => (v.c, v.ins)}"
    note "exterior"
    -- the names: the present period, and one date of an older one
    let P := fams.map (·.1)
    let k := if P.length = 0 then 0 else u % P.length
    let old : List (ℕ × ℕ) := if k = 0 then [] else let π := P[k]!; let π' := P[k - 1]!; [(π, π + u % (π' - π + 1))]
    for (π, t) in (match P.head? with | none => [] | some π => [(π, D)]) ++ old do
      let K := M.desk q s π t
      let g := (fams.find? fun y => decide (y.1 = π)).map (·.2.2) |>.getD #[]
      let g' := outs[t]!
      let Q := M.door s t
      for i in [0 : m + 1] do for j in [i : n + 1] do
        let xs := (List.range (j - i + 1)).map fun (k : ℕ) => ((i + k : ℕ) : ℤ)
        let best (h : Array (Array ℤ)) : ℤ := xs.foldl (fun a x => max a (look h i x + look true_[t]! x j)) (-1)
        let at_ (h : Array (Array ℤ)) (x : ℤ) : ℤ := if (i : ℤ) ≤ x ∧ x ≤ j then look h i x + look true_[t]! x j else -1
        let msg (w : String) (v x y : ℤ) := s!"{w}: seed {seed}, now {D}, period {π}, date {t}, name {i}, exit {j}: answer {v} at {x}, true {y}, first points {Zs[0]!}, events {(E.toList.take D).map fun v => (v.c, v.ins)}"
        let kind (x : ℤ) : ℕ := if x < 0 then 0 else kindNo S t (Q.find x j).val
        let w := best g
        match (K.frozen [((i : ℤ), (j : ℤ))]).val with
        | [h] =>
          let least := (xs.find? fun x => decide (at_ g x = w)).getD (-1)
          froz := froz.add (kind least) (decide (h.val = w ∧ h.site = least)) (msg "frozen" h.val h.site w)
        | _ => froz := froz.add 0 false (msg "frozen, no answer" 0 0 w)
        let w' := best g'
        match (K.points [⟨i, j, i, j, runsOf (fun x => look g' i x - look g i x) i j⟩]).val with
        | [h] => pnts := pnts.add (kind h.site) (decide (h.val = w' ∧ at_ g' h.site = w')) (msg "points" h.val h.site w')
        | _ => pnts := pnts.add 0 false (msg "points, no answer" 0 0 w')
    IO.eprintln (door.show "  so far, ask")
    if ex > 0 then IO.eprintln (froz.show "  so far, frozen"); IO.eprintln (pnts.show "  so far, true")
  let c := (GroupSt.cells (T := T) s).toList
  let gs := bases (T := T) s
  let lows := c.filterMap fun c => match c with | .inr (.inr x) => some (show Low.Cross (lower B) from x) | _ => none
  IO.println s!"seed {seed}, n {n}, events {evs}, bad {bad}, layers {H}: generations {gs.length} ({(gs.filter fun b => decide b.P.dom.Small).length} small), high cells {(c.filter fun c => match c with | .inl (.inr _) => true | _ => false).length}, small high {(c.filter fun c => match c with | .inl (.inl _) => true | _ => false).length}, low cells {lows.length}, adoptions {turned}, openings after the birth {(lows.map fun x => x.m - 1).sum}, families {fams.length}"
  IO.println (door.show "ask")
  if ex > 0 then
    IO.println (froz.show "names, frozen")
    IO.println (pnts.show "names, true")
  (← IO.getStdout).flush

end RangeLIS.Curve.Ind.Comp.Try
