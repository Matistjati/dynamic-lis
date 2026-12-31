import RangeLIS.Curve.OTool
import RangeLIS.Curve.PCellKit
import RangeLIS.Curve.USStDefs
import RangeLIS.Curve.DoorPartK
import RangeLIS.Curve.BKitDefs
import RangeLIS.Curve.ACut
import RangeLIS.Curve.ADefs
import RangeLIS.Curve.ETopDefs
import RangeLIS.Curve.CSense
import RangeLIS.PaperText.IText

/-!
# A run of the composed step against its bill (a test, not a part of the library)

**Paper:** `lem:setup`.

`trial` plays `compose` with the real tools on a random history and compares, for each kind of work, the steps that were counted with what `billOf` charges.  `billOf` itself uses `classical`; here its formula is computed from the calls: lives by `SmallTool.at`, `HighTool.at`, `LowTool.at`, searches by the calls in `nameCost`.  The shares of one event are replaced by their sum, `logCost + closings` (at most).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp.Try

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (Ev innerT)

/-- The real logs; only the quota `S / 256 L⁶` of a small triangle, which is `0` for toy numbers, is replaced by `Qs`. -/
def toyLog (Qs : ℕ) : LogTool := ⟨Logs.LogSt, fun fx Z => do let r ← Logs.startT fx Z; return ({ r.1 with Qs := Qs }, r.2), Logs.eventT, Logs.putT, Logs.seesT, Logs.kitOf⟩

/-- `Logs.cutT` with `M` bins instead of `256 L⁶`: with the real number there is no high cell before the chains have `256 L⁶` points. -/
def toyCut (M : ℕ) (q : Plot) : Steps (List (Box × Bool × List Point)) := do
  let μ := q.dom.c₁
  let below ← filterL (fun z : Point => decide (z.2 ≤ μ)) q.pts
  let above ← filterL (fun z : Point => decide (μ < z.2)) q.pts
  let L ← RangeLIS.BelowHalf.crossS M 1 q.dom.r₁ μ q.dom.c₂ below above
  let E ← RangeLIS.BelowHalf.entriesS q.pts 0 L
  mapL (fun e : RangeLIS.BelowHalf.Entry => (Logs.boxOf e.term, e.term.kind.isHigh, e.pts)) E

def tools (B Qs M : ℕ) : Tools := ⟨toyLog Qs, Little.smallTool innerT, toyCut M, Tall.highTool, Low.lowTool, Quest.names B, doorTool⟩

instance : Inhabited Ev := ⟨⟨(0, 0), false⟩⟩

/-- Longest chains of `Z` (by slot) with heights in `(x, j]`, for `j = 0 … n`. -/
def lens (n : ℕ) (Z : List Point) (x : ℤ) : Array ℤ :=
  Z.foldl (fun v c => if x < c.2 then let u := v[(c.2 - 1).toNat]! + 1; v.mapIdx fun j w => if c.2 ≤ (j : ℤ) then max w u else w else v) (Array.replicate (n + 1) 0)

def tab (n m : ℕ) (Z : List Point) : Array (Array ℤ) := ((List.range (m + 1)).map fun i => lens n Z i).toArray
def look (T : Array (Array ℤ)) (i x : ℤ) : ℤ := if i ≤ x then (T.getD i.toNat #[]).getD x.toNat 0 else 0

def put (c : Point) : List Point → List Point
  | [] => [c]
  | q :: L => if c.1 < q.1 then c :: q :: L else q :: put c L
def app (v : Ev) (Z : List Point) : List Point := if v.ins then put v.c Z else Z.filter fun q => q ≠ v.c

/-- One random event with slots `lo + 1 … lo + X`; heights that `Z'` has are not used. -/
def draw (n X : ℕ) (lo : ℤ) (Z Z' : List Point) (st : StdGen) : Ev × StdGen := Id.run do
  let mut st := st
  for _ in [0 : 200] do
    let (s, a) := randNat st 1 X; let (h, b) := randNat a 1 n; st := b
    match Z.find? fun c => decide (c.1 = lo + s) with
    | some c => return (⟨c, false⟩, st)
    | none => if (Z ++ Z').all fun c => decide (c.2 ≠ (h : ℤ)) then return (⟨(lo + s, (h : ℤ)), true⟩, st)
  return (⟨Z.headD (lo + 1, 1), false⟩, st)

def noVersions : Low.Versions Low.Ver := ⟨⟨0, 0, 0, .cold⟩, (RangeLIS.BelowHalf.Store.Table.start 0 0).val⟩

/-- Calls, counted steps, bill, least and greatest call. -/
structure Row where
  calls : ℕ := 0
  cost : ℕ := 0
  bill : ℕ := 0
  lo : ℕ := 10 ^ 12
  hi : ℕ := 0
  deriving Inhabited

def Row.add (r : Row) (cost bill : ℕ) : Row := ⟨r.calls + 1, r.cost + cost, r.bill + bill, min r.lo cost, max r.hi cost⟩
def Row.show (r : Row) (s : String) : String :=
  s!"{s}: calls {r.calls}, counted {r.cost} (one call {if r.calls = 0 then 0 else r.lo} … {r.hi}), bill {r.bill}, bill/counted {(r.bill * 100 / max r.cost 1 : ℕ)} %"

variable {T : Tools} {A A' : Maker}

/-- `lifeCost` for both accounts. -/
def life (W : Truth) (I : Place) (s : GroupSt T A A') (b : Base) (v : ℕ) (shut : Bool) : ℕ :=
  if b.P.dom.Small then (T.small.at W I ⟨s.fx, b.P.dom, b.P.p, b.D, b.P.pts⟩ v shut).cost
  else ((plotsOf T s.fx b.P b.D).map fun c => if c.1 then ((T.high A).at W I c.2 v shut).cost else ((T.low A').at W I c.2 v shut).cost).sum

def ownOf (T : Tools) (fx : Fix) (b : Base) : ℕ := 8 * (b.g.terms.length + 1) + if b.P.dom.Small then 0 else (T.cut ⟨fx, b.P.dom, b.P.p, b.D, b.P.pts⟩).cost

def bases (s : GroupSt T A A') : List Base := s.gens.toList.map (·.b)

/-- The state without searches. -/
def bare (s : GroupSt T A A') : GroupSt T A A' := { s with fam := none, gens := s.gens.map fun x => { x with names := none } }

def kind (b : Base) : ℕ := if b.P.dom.Small then 0 else 1

/-- `mono`: the first points are an increasing chain.  `art`: artificial families, only noted (`open_`), with empty direct data.
`evs` events on `n` heights, a new family of `m + 1` names after every `ex` of them. -/
def trial (T : Tools) (B : ℕ) (A A' : Maker) (N : Num) (n m evs ex draws seed : ℕ) (mono art : Bool) : IO Unit := do
  let mut st := mkStdGen seed
  let mut Z : List Point := []
  let mut O : List Point := []
  for _ in [0 : n / 2] do
    let (v, a) := draw n n 0 Z O st; st := a; if v.ins then Z := app v Z
  if mono then Z := (List.range n).filterMap fun i => if i % 4 = 3 then none else some ((i + 1 : ℤ), (i + 1 : ℤ))
  for _ in [0 : n / 4] do
    let (v, a) := draw n n (-n) O Z st; st := a; if v.ins then O := app v O
  let mut χ : Array ℕ := #[]
  for _ in [0 : draws] do
    let (x, a) := randNat st 0 1000000; st := a; χ := χ.push x
  let Z₀ := Z
  -- all events, and the points at every date
  let mut E : Array Ev := #[]
  let mut Zs : Array (List Point) := #[Z]
  for _ in [0 : evs] do
    let (v, a) := draw n n 0 Z O st; st := a; Z := app v Z; E := E.push v; Zs := Zs.push Z
  let W : Truth := ⟨n, n, Z₀.toFinset, E.toList, draws, fun i => χ[i.1]!⟩
  let I : Place := ⟨false, 0, n, 0, n, 0⟩
  let M := composeMake T B N A A'
  let b₀ := M.birth W.seed I Z₀
  let mut s : GroupSt T A A' := b₀.val
  let mut work := b₀.cost
  let mut acc := ((bases s).map fun b => ownOf T s.fx b + 4 * life W I s b 0 false).sum
  let birthRow := Row.add {} b₀.cost acc
  -- the life of each generation until the last event it has seen
  let mut paid : Array ℕ := ((bases s).map fun b => life W I s b 0 false).toArray
  let mut touch : Array Row := #[{}, {}]
  let mut close : Array Row := #[{}, {}]
  let mut born : Array Row := #[{}, {}]
  let mut quiet : Row := {}
  let mut logs : Row := {}
  let mut names : Row := {}
  let mut first : Row := {}
  let mut later : Row := {}
  let mut opens : Row := {}
  let mut ask : Array Row := #[{}, {}, {}, {}]
  let mut rest := 0
  let mut short := 0
  let mut double := 0
  let mut starts := 0
  let mut moves := 0
  let mut shifts := 0
  let mut fams : List (ℕ × Array (Array ℤ) × Array (Array ℤ)) := []
  let mut q : Lent := ⟨0, m, fun i => do tick; return i, fun _ _ _ => return 0, fun _ _ _ => return 0⟩
  for D in [0 : evs + 1] do
    if D > 0 then
      let v := E[D - 1]!
      let r := M.act q s D (.event v)
      let s' : GroupSt T A A' := r.val
      work := work + r.cost
      -- the parts of the counted cost
      let c₀ := (eventT q D v (bare s)).cost
      let e := T.log.event s.fx D v s.logs
      let mut u : GroupSt T A A' := { s with logs := e.val.1, clock := s.clock + 1 }
      let mut parts := e.cost
      for g in e.val.2.1 do
        let x := genEventT D v g u; u := x.val; parts := parts + x.cost
        match s.gens[g.name]? with
        | none => pure ()
        | some y =>
          let l := life W I s y.b D false
          let a := 4 * (l - paid[g.name]!)
          paid := paid.set! g.name l
          touch := touch.modify (kind y.b) fun z => z.add x.cost a
          acc := acc + a
      let mut new : List Gen := []
      for x in e.val.2.2 do
        let c := genCloseT D x.1 u; let w := bornT D x.2 c.val
        parts := parts + c.cost + w.cost; u := w.val.2; new := new ++ w.val.1
        match s.gens[x.1.name]? with
        | none => pure ()
        | some y =>
          let a := 4 * (life W I s y.b D true - paid[x.1.name]!)
          close := close.modify (kind y.b) fun z => z.add c.cost a
          acc := acc + a
        let nb := w.val.1.filterMap fun g => (w.val.2.gens[g.name]?).map (·.b)
        let ls := nb.map fun b => life W I s b D false
        paid := paid ++ ls.toArray
        let a := (nb.map fun b => ownOf T s.fx b).sum + 4 * ls.sum
        born := born.modify (kind ((s.gens[x.1.name]?.map (·.b)).getD ⟨x.1, ⟨x.1.dom, 0, []⟩, 0, 0, 0⟩)) fun z => z.add w.cost a
        acc := acc + a
      let p := T.log.put new u.logs
      parts := parts + p.cost
      if e.val.2.2 = [] then quiet := quiet.add (e.cost + p.cost) 0
      else
        logs := logs.add (e.cost + p.cost) (e.cost + p.cost + e.val.2.2.length)
        acc := acc + e.cost + p.cost + e.val.2.2.length
      if e.val.2.2.length ≥ 2 then double := double + 1
      if s'.fam.isSome then
        let k := s'.ask q
        let shut := e.val.2.2.map fun x => x.1.name
        let mut a := 0
        for y in s'.gens do
          if y.b.D = D then
            let c := (T.name.start k (!art) ((s'.fam.map (·.2)).getD 0) y.b.g D).cost
            a := a + c; starts := starts + 1; ask := ask.modify (kind y.b) fun z => z.add c 0
          else if (e.val.2.1.any fun g => decide (g.name = y.b.g.name)) && !shut.contains y.b.g.name then
            match GroupSt.searches s y.b.g.name with
            | some z =>
              let c := (T.name.move k y.b.g D v z).cost
              a := a + c; moves := moves + 1; ask := ask.modify (kind y.b + 2) fun z => z.add c 0
            | none => pure ()
        names := names.add (r.cost - c₀) a
        acc := acc + a
      rest := rest + (c₀ - parts)
      if c₀ < parts then short := short + 1
      s := s'
    if D % ex = 0 && art then
      let r := openT D ⟨#[], 0, .nil, .nil⟩ noVersions s
      opens := opens.add r.cost 0
      s := r.val
    if D % ex = 0 && !art then
      let old := fams.head?
      if D > 0 then let (v, a) := draw n n (-n) O Zs[D]! st; st := a; O := app v O
      let f := tab n m O
      fams := (D, f, tab n m (O ++ Zs[D]!)) :: fams
      let F := fams
      let get (h : (ℕ × Array (Array ℤ) × Array (Array ℤ)) → Array (Array ℤ)) (π : ℕ) (i x : ℤ) : ℤ := ((F.find? fun y => decide (y.1 = π)).map fun y => look (h y) i x).getD 0
      q := ⟨0, m, fun i => do tick; return i, fun π i x => do tick; return get (·.2.1) π i x, fun π i x => do tick; return get (·.2.2) π i x⟩
      let mut L : List Shift := []
      match old with
      | none => pure ()
      | some y => for i in [0 : m + 1] do for x in [1 : n + 1] do
          let d := look f i x - look y.2.1 i x; let d' := look f i ((x : ℤ) - 1) - look y.2.1 i ((x : ℤ) - 1)
          if d ≠ d' then L := L ++ [((i : ℤ), ((x : ℤ), (n : ℤ), d - d'))]
      shifts := shifts + L.length
      let r := M.act q s D (.expose L)
      let s' : GroupSt T A A' := r.val
      let G := ((T.log.kit s.logs).all D).val
      let k := s'.ask q
      let mut a := 0
      for g in G do
        match old with
        | none => a := a + (T.name.start k true D g D).cost + 8
        | some _ => if cutting L g ≠ [] then a := a + ((GroupSt.searches s g.name).map fun z => (T.name.set k g D (cutting L g) z).cost).getD 0 + 8
      if old.isNone then first := first.add r.cost a else later := later.add r.cost a
      s := s'
  let gs := bases s
  IO.println s!"n {n}, events {evs}, S {N.S}, points {Z₀.length}: generations {gs.length} ({(gs.filter fun b => decide b.P.dom.Small).length} small), terms {s.cells.size} (large high {(s.cells.toList.filter fun c => match c with | .inl (.inr _) => true | _ => false).length}, large low {(s.cells.toList.filter fun c => match c with | .inr (.inr _) => true | _ => false).length}), events with two closings {double}, starts {starts}, moves {moves}, shifts {shifts}"
  IO.println (birthRow.show "birth of the group")
  for i in [0, 1] do
    let w := if i = 0 then "small" else "large"
    IO.println (touch[i]!.show s!"event at a {w} generation")
    IO.println (close[i]!.show s!"closing of a {w} generation")
    IO.println (born[i]!.show s!"births after a {w} closing")
  IO.println (logs.show "logs, events with a closing")
  IO.println (quiet.show "logs, quiet events (last summand)")
  IO.println (names.show "searches at events")
  IO.println (ask[0]!.show "  of these: start, small")
  IO.println (ask[1]!.show "  start, large")
  IO.println (ask[2]!.show "  move, small")
  IO.println (ask[3]!.show "  move, large")
  IO.println (first.show "first family")
  IO.println (later.show "next families")
  IO.println (opens.show "openings of artificial families")
  IO.println s!"glue of the events, in no account: {rest}; events with parts > whole: {short}"
  IO.println s!"work {work}, accounts {acc}, ratio {(acc * 100 / work : ℕ)} %, base of the last summand {Z₀.length + N.S + N.S * evs}, least K {(work - acc) / (Z₀.length + N.S + N.S * evs)}"

def num (S : ℕ) : Num := ⟨S, 2, 2, 2, 2, 2, 2, 2, 2, 2⟩

end RangeLIS.Curve.Ind.Comp.Try
