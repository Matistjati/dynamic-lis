module

public import RangeLIS.CubeOuter.Algorithm
public meta import RangeLIS.CubeOuter.Algorithm

/-!
# The program `cubeOps` against brute force: variants, runs, counters

`ops m κ c T M R H` is `cubeOps T M R` with the constant 400 of the cutter replaced by `κ`, the factor 1 for the size of a layer by `c`, the clock by
`H` (a block is built anew when `H < 2 · used + 4`), and the planted error `m`; `ops_real`: for `.none`, 400, 1 and `H = T` it is `cubeOps` itself.
`play` runs it against an array that is kept by brute force and compares after every assignment the answer and **the tails at every boundary**. The
counters (`Tally`) say what was exercised; what an event changes is read from the brute force, not from the program.
-/

@[expose] public section

set_option autoImplicit false

namespace Smoke.Cube

open DynLIS.CubeOuter DynLIS.CubeBlock DirectLIS WaveLIS RangeLIS RangeLIS.Steps

/-! ### The program with planted errors -/

/-- The planted errors: a tail is not moved; no block is built anew; a row tree is not repaired; it is repaired at all marks but the last; the
transfer of a strip stays old; the wave does not cross a strip; a local event has no walk; the walk does not test the first key where the second half
of the pivot grew; a change stops in the next block. -/
inductive Mut where
  | none | tail | clock | tree | mark | strip | wave | walk | gain | halt
  deriving DecidableEq, Repr

def muts : List (String × Mut) := [("none", .none), ("tail", .tail), ("clock", .clock), ("tree", .tree), ("mark", .mark), ("strip", .strip),
  ("wave", .wave), ("walk", .walk), ("gain", .gain), ("halt", .halt)]

def treesV : Mut → TreeOps RowTree
  | .tree => { treeOps with repair := fun _ _ _ t => return t }
  | .mark => { treeOps with repair := fun e cs ms t => treeOps.repair e cs ms.dropLast t }
  | _ => treeOps

/-- The state of a block in the program. -/
abbrev State := O5.Table (Layer (K9.Face (K8.Leg K4.Snap (K6.Strip CellSum) (K5.Sel SegMap) CellSum)) RowTree)
  (ShortPart (K9.Whole (K6.Strip CellSum)) RowTree)

def stripsV : Mut → StripOps (K6.Strip CellSum)
  | .strip => { stripOps domOps with toggle := fun s z => do let o ← (stripOps domOps).toggle s z; return (s, o.2) }
  | _ => stripOps domOps

def wavesV : Mut → WaveOps
  | .wave => { waveOps with pass := fun _ _ _ _ _ _ _ _ => return Option.none }
  | _ => waveOps

variable (m : Mut) (κ c T M R : ℕ)

def sideV := legsOps domOps snapOps (K5.selOps mapOps) (stripsV m) (wavesV m)
def legsV (n : ℕ) (l r : ℤ) := legOps (sideV m) T n l r
def shortsV (n : ℕ) (l r : ℤ) := DynLIS.CubeBlock.shortOps (stripsV m) n l r
def longV (n : ℕ) (l r : ℤ) := layerOps (legsV m T n l r) (treesV m)
def shortV (n : ℕ) (l r : ℤ) := shortPartOps (shortsV m n l r) (treesV m)

def quietV (n : ℕ) (l r : ℤ) :=
  blockOps (M := M) (R := R) ⟨O2.cutterWith κ, longV m T n l r, O3.pivot, shortV m n l r, tableOps M _ _⟩ T c fun s _ _ _ _ => return (s, Option.none)

def fuelV : Mut → ℕ
  | .walk => 0
  | _ => O6.fuelOf T M R c

/-- The layers as the local event sees them. -/
def heardV (n : ℕ) (l r : ℤ) :=
  let O := longV m T n l r
  match m with
  | .gain => { O with event := fun d z a s => do let e ← O.event d z a s; return (e.1, e.2.1, e.2.2.map fun _ => Option.none) }
  | _ => O

def kitV (n : ℕ) (l r : ℤ) :=
  O6.Kit.mk (quietV m κ c T M R n l r) (tableOps M _ _) (heardV m T n l r) (O3.half (legsV m T n l r)) (shortV m n l r) (fuelV c T M R m)

def blockV (n : ℕ) (l r : ℤ) : BlockOps State M R :=
  let O := O6.eventOps (kitV m κ c T M R n l r)
  match m with
  | .halt => { O with external := fun s f d d' I => do let e ← O.external s f d d' I; return (e.1, Option.none) }
  | _ => O

/-- The whole structure, with a number `H` for the clock (`T` in the algorithm). Two errors are made here: the clock never
strikes; the first tail after the block of the cell is put back. -/
def ops (H : ℕ) : ChainOps (O7.Chain State) M R :=
  let O := O7.Blocks.of (blockV m κ c T M R)
  match m with
  | .clock => chainOps O 1000000000
  | .tail => { chainOps O H with step := fun ω g o => do
      let e ← (chainOps O H).step ω g o
      let k := o.1 / M + 1
      return if o.1 < g.cells.size ∧ k ≤ g.cells.size / M then ({ e.1 with tails := e.1.tails.setIfInBounds k (g.tails.getD k .nil) }, e.2) else e }
  | _ => chainOps O H

/-- Without planted error and with the constants of the algorithm this is the program of the final theorem. -/
theorem ops_real : ops .none 400 1 T M R T = cubeOps T M R := rfl

/-! ### Brute force -/

/-- Patience on a sorted array: the first entry `≥ y` becomes `y`. -/
def push (t : Array ℤ) (y : ℤ) : Array ℤ := Id.run do
  let mut lo := 0; let mut hi := t.size
  while lo < hi do
    let k := (lo + hi) / 2
    if t.getD k 0 < y then lo := k + 1 else hi := k
  return if lo < t.size then t.setIfInBounds lo y else t.push y

/-- The tails of the cells before `0, M, 2 M, …`, and of all cells. -/
def tailsOf (M : ℕ) (a : Array (Option ℤ)) : Array (Array ℤ) := Id.run do
  let mut t : Array ℤ := #[]; let mut out : Array (Array ℤ) := #[#[]]
  for i in [0:(a.size / M + 1) * M] do
    if let some y := a.getD i none then t := push t y
    if (i + 1) % M = 0 then out := out.push t
  return out

/-- The LIS from the tails agrees with the specification (used on small arrays). -/
def lisOk (a : Array (Option ℤ)) (t : Array (Array ℤ)) : Bool := (t.back?.getD #[]).size = DynLIS.lis (DynLIS.vals a.toList)

/-! ### Runs -/

structure Tally where
  runs : ℕ := 0
  assigns : ℕ := 0
  outside : ℕ := 0
  events : ℕ := 0
  /-- events that change the profile after their own block / that a later block stops / the most boundaries that one event changes -/
  leave : ℕ := 0
  stop : ℕ := 0
  /-- calls of `external` where the change goes on into the next block -/
  goOn : ℕ := 0
  far : ℕ := 0
  builds : ℕ := 0
  changed : ℕ := 0
  /-- after a build: windows, windows of the larger scales, kept layers with a pivot, pivots -/
  windows : ℕ := 0
  wide : ℕ := 0
  layers : ℕ := 0
  pivots : ℕ := 0
  wrong : ℕ := 0
  badTails : ℕ := 0
  wrongRuns : ℕ := 0
  /-- values that are larger than `B`: the run is outside the theorem, and the test is wrong -/
  tooBig : ℕ := 0
  startSteps : ℕ := 0
  steps : ℕ := 0
  worst : ℕ := 0

def Tally.add (s t : Tally) : Tally :=
  ⟨s.runs + t.runs, s.assigns + t.assigns, s.outside + t.outside, s.events + t.events, s.leave + t.leave, s.stop + t.stop, s.goOn + t.goOn,
    max s.far t.far, s.builds + t.builds, s.changed + t.changed, s.windows + t.windows, s.wide + t.wide, s.layers + t.layers, s.pivots + t.pivots,
    s.wrong + t.wrong, s.badTails + t.badTails, s.wrongRuns + t.wrongRuns, s.tooBig + t.tooBig, s.startSteps + t.startSteps,
    s.steps + t.steps, max s.worst t.worst⟩

def Tally.str (t : Tally) : String :=
  s!"{t.runs} runs, {t.assigns} assignments ({t.outside} outside), {t.events} events, {t.leave} change a later boundary: {t.stop} stop in a later " ++
  s!"block, {t.goOn} times a change goes on, at most {t.far} boundaries; {t.builds} builds after the start, {t.changed} answers that change; " ++
  s!"{t.windows} windows ({t.wide} wide), {t.layers} layers with {t.pivots} pivots; " ++
  s!"WRONG answers {t.wrong}, states {t.badTails}, runs {t.wrongRuns}" ++ if t.tooBig = 0 then "" else s!"; NOT A TEST: {t.tooBig} values above B"

/-- Windows, wide ones, layers with a pivot, pivots of one block. -/
def look {σ τ υ : Type} (b : O5.Table (Layer σ τ) υ) : ℕ × ℕ × ℕ × ℕ :=
  let rec rooms : O5.Tr (Room (Layer σ τ) υ) → List (Room (Layer σ τ) υ)
    | .nil => []
    | .leaf x => [x]
    | .node _ l r => rooms l ++ rooms r
  let rs := b.flatMap fun r => rooms r.tree
  let ls := (rs.flatMap fun r => r.layers.map fun s => s.front.ps.size).filter (0 < ·)
  (rs.length, (rs.filter fun r => 0 < r.win.k).length, ls.length, ls.sum)

/-- The bound for the values of the arrays below. -/
def boundOf (kind N : ℕ) : ℕ := match kind with
  | 6 => 2 * N + 16
  | 7 | 9 => 4 * N + 4
  | _ => max N 4

/-- One run: `next i a h` is assignment number `i`, given the array and the answers so far, latest first. `deep`: compare all tails and look into new
blocks. -/
def play (m : Mut) (κ c T M R H : ℕ) (B : ℕ) (ω : Tape (Shared.Scale M) R) (a₀ : Array (Option ℤ)) (s : ℕ)
    (next : ℕ → Array (Option ℤ) → List ℕ → Op) (deep : Bool) : Tally := Id.run do
  let E := ops m κ c T M R H
  let mut a := a₀
  let st := E.start B ω a.toList
  let mut g := st.val
  let mut t : Tally := { runs := 1, startSteps := st.cost, tooBig := (a₀.filter fun y => decide (B < (y.getD 0).natAbs)).size }
  let mut T₀ := tailsOf M a
  let mut hist : List ℕ := []
  let count (t : Tally) (k : ℕ) (g : O7.Chain State) : Tally := match g.slots.getD k none with
    | some b =>
      let v := look b.st
      { t with windows := t.windows + v.1, wide := t.wide + v.2.1, layers := t.layers + v.2.2.1, pivots := t.pivots + v.2.2.2 }
    | none => t
  let same (T₀ : Array (Array ℤ)) (g : O7.Chain State) : Bool := !deep || g.tails.map (fun x => x.toList.toArray) == T₀
  if deep then for k in [0:a.size / M + 1] do t := count t k g
  if !same T₀ g then t := { t with badTails := t.badTails + 1 }
  for i in [0:s] do
    let o := next i a hist
    if B < o.2.natAbs then t := { t with tooBig := t.tooBig + 1 }
    let last := (T₀.back?.getD #[]).size
    let e := E.step ω g o
    g := e.val.1
    hist := e.val.2 :: hist
    t := { t with assigns := t.assigns + 1, steps := t.steps + e.cost, worst := max t.worst e.cost }
    if o.1 < a.size then
      let k := o.1 / M
      let middle := a.setIfInBounds o.1 none
      let after := a.setIfInBounds o.1 (some o.2)
      for (x, y) in (if (a.getD o.1 none).isSome then [(a, middle)] else []) ++ [(middle, after)] do
        t := { t with events := t.events + 1 }
        if deep then
          let P := tailsOf M x; let Q := tailsOf M y
          let d := ((List.range (P.size - (k + 1))).takeWhile fun j => P.getD (k + 1 + j) #[] != Q.getD (k + 1 + j) #[]).length
          -- boundaries `k + 1, …, k + d` change; every one but the last is followed by a block that is told
          if 0 < d then
            t := { t with leave := t.leave + 1, far := max t.far d }
            if k + d + 1 < P.size then t := { t with stop := t.stop + 1, goOn := t.goOn + (d - 1) }
            else t := { t with goOn := t.goOn + (d - 1) }
      a := after
      if ((g.slots.getD k none).map (·.used)) = some 0 then
        t := { t with builds := t.builds + 1 }
        if deep then t := count t k g
    else t := { t with outside := t.outside + 1 }
    T₀ := tailsOf M a
    let right := (T₀.back?.getD #[]).size
    if right ≠ last then t := { t with changed := t.changed + 1 }
    if e.val.2 ≠ right then t := { t with wrong := t.wrong + 1 }
    if !same T₀ g then t := { t with badTails := t.badTails + 1 }
  return if 0 < t.wrong then { t with wrongRuns := 1 } else t

/-! ### Arrays, assignments, tapes -/

def lcg (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
/-- A number below `k` from the seed `s` and a counter. -/
def rnd (s i k : ℕ) : ℕ := lcg (lcg (lcg (s * 1000003 + i))) / 2 ^ 24 % k

/-- The kinds: 0 random; 1 increasing with some noise; 2 few different values; 3 decreasing; 4 increasing pieces that start again;
5 all equal at first; 6 a rising first half below a second half without order (so that chains through a pivot in the first half have many ways to
go on); 7 increasing, and the assignments replace one cell after the other (so that the pivots of the last build go away). -/
def value (kind N B seed i : ℕ) (x : ℕ) : ℤ :=
  let up : ℤ := (2 * B * min x N / max 1 N : ℕ) - (B : ℤ)
  let any : ℤ := (rnd seed (2 * i) (2 * B + 1) : ℕ) - (B : ℤ)
  let noise := rnd seed (2 * i + 1) 6 = 0
  match kind with
  | 0 => any
  | 1 => if noise then any else up
  | 2 => (rnd seed (2 * i) 3 : ℕ) - 1
  | 3 => if noise then any else -up
  | 4 => if noise then any else ((x * 7 % (2 * B + 1) : ℕ) - (B : ℤ))
  | 6 => if x < N / 2 then 4 * (x : ℤ) else ((2 * N + rnd seed (2 * i) 16 : ℕ) : ℤ)
  | 7 => 4 * (x : ℤ) + (i / max 1 N : ℕ) % 4
  | _ => if noise then any else 1

/-- About one cell in seven is empty. -/
def array (kind N B seed : ℕ) : Array (Option ℤ) :=
  (Array.range N).map fun x => if rnd seed (3 * x + 700001) 7 = 0 then none else some (value kind N B (seed + 1) x x)

/-- Assignments that use the last answer: a third of them near the one before, some outside, some with the value that the cell has. -/
def assignment (kind N B seed : ℕ) (i : ℕ) (a : Array (Option ℤ)) (h : List ℕ) : Op :=
  if kind = 7 then (i % max 1 N, value 7 N B seed (i + N) (i % max 1 N)) else
  let s := seed + 31 * h.headD 0
  let x := if rnd s (5 * i) 3 = 0 then rnd seed (i / 9 + 900001) (max 1 N) else rnd s (5 * i + 1) (N + 2)
  if rnd s (5 * i + 2) 11 = 0 then (x, (a.getD x none).getD 0) else (x, value (if rnd s (5 * i + 3) 4 = 0 then 0 else kind) N B (s + 2) i x)

/-- The table of ranks from random words, as in the theorem. -/
def words (seed T M R : ℕ) : Tape (Shared.Scale M) R :=
  DynLIS.Headline.ranks T M fun r : Fin R => Fin.ofNat (2 ^ Shared.width T M) (rnd seed r (2 ^ 40))

/-- The same with `κ` in place of 400: word `r` gives the rank `1 + (word mod 2^p)`, where `2^p` is the least power of two that is at least
`2 κ T 2^k`. -/
def scaled (seed κ T M R : ℕ) : Tape (Shared.Scale M) R := fun k r => rnd seed r.val (2 ^ 40) % 2 ^ Nat.clog 2 (2 * κ * (T * 2 ^ k.val)) + 1

/-- Every rank from 1 to `R`, in every window. -/
def allRanks (M R : ℕ) : Tape (Shared.Scale M) R := fun _ r => r.val + 1

/-- Few ranks, all small: number `r` of the scale `k` is between 1 and `h`. -/
def fewRanks (seed h M R : ℕ) : Tape (Shared.Scale M) R := fun k r => rnd (seed + 77) (100 * k.val + r.val) h + 1

/-- Ranks that no point has. -/
def noRanks (M R : ℕ) : Tape (Shared.Scale M) R := fun _ _ => 1000000000

end Smoke.Cube
