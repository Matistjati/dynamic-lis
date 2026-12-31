import RangeLIS.Curve.ERightStatements
import Tests.Lib.BelowPieceCases

/-!
# E3: random test of the selectors on whole small triangles against brute force

**Paper:** `lem:right`.

The programs of `ERightDefs.lean` run here on the triangles of B4 with the legs and short transfers of paper 2 by enumeration, with junk reports outside of the domain (`naive`).  Points near the diagonal, so that there are high cells with several pivots in a layer; events: a point goes, a point comes.
Every layer of every high cell is asked at **every date of the life so far**, for random pairs, and compared with the largest sum over the pivots, both legs from the points of that date.  Planted errors in the program: `bad`.
-/

namespace RangeLIS.Curve.Few.Test

open RangeLIS.Curve.Little RangeLIS.BelowHalf.Piece

abbrev Rnd := StateM StdGen
def pick (a b : Nat) : Rnd Nat := modifyGet fun s => randNat s a b

/-- The longest increasing chain of the points in `(p, r]`; `Z` by slots. -/
def chain (Z : List (Int × Int)) (p r : Int × Int) : Int := Id.run do
  let mut t : Array Int := #[]
  for z in Z do
    if p.1 < z.1 && z.1 ≤ r.1 && p.2 < z.2 && z.2 ≤ r.2 then
      let mut k := 0
      while k < t.size && t[k]! < z.2 do k := k + 1
      t := if k < t.size then t.set! k z.2 else t.push z.2
  return t.size

structure Stat where
  asks : Nat := 0
  wrong : Nat := 0
  old : Nat := 0
  tree : Nat := 0
  pending : Nat := 0
  none_ : Nat := 0
  cells : Nat := 0
  layers : Nat := 0
  noChange : Nat := 0
  changes : Nat := 0
  bad : Array Nat := #[0, 0, 0, 0, 0]
deriving Repr

def K₀ := BelowHalf.Piece.Cases.naive

/-- A question with a planted error: 1 the legs of the last date with the selector of the asked date; 2 the selector of the birth; 3 the selector of the last date with the legs of the asked one; 4 the next layer. -/
def wrongAsk {σs σl : Type} (K₀ : BelowHalf.Piece.Inner σs σl) (w : Nat) (q : Site) (c : High σl) (E : Fast) (s last γ : Nat) (x j : Int) : Option Int := (do
  let get := fun (sv su γ' : Nat) => (do
    let l ← nthT c.lays γ
    let v ← c.log.at_ sv
    let u ← E.log.at_ su
    let v ← nthT (v.getD []) γ
    let u ← nthT (u.getD []) γ'
    match l, v, u with
    | some l, some v, some u => u.askT E.D (legsOf K₀ q l v.st) (geoOf c.t l) x j
    | _, _, _ => return none : Steps (Option Int))
  match w with
  | 1 => get last s γ
  | 2 => get s 0 γ
  | 3 => get s last γ
  | _ => get s s ((γ + 1) % c.lays.length) : Steps (Option Int)).val

def one (N S M wide events asks : Nat) (st : Stat) : Rnd Stat := do
  let mut st := st
  let mut keys : Array (Nat × Nat) := #[]
  for i in [0:N] do keys := keys.push (2 * wide * i / 2 + (← pick 0 (wide * wide)), i)
  let ord := keys.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  let mut ht : Array Nat := Array.replicate N 0
  for k in [0:N] do ht := ht.set! ord[k]!.2 (k + 1)
  let all : Array (Int × Int) := (Array.range N).map fun (i : Nat) => (((i + 1 : Nat) : Int), ((ht[i]! : Nat) : Int))
  let mut on : Array Bool := #[]
  for _ in [0:N] do on := on.push ((← pick 0 7) != 0)
  let list := fun (on : Array Bool) => ((List.range N).filter fun i => on[i]!).map fun i => all[i]!
  let mut ws := []
  for _ in [0:4] do ws := (← pick 0 1000000) :: ws
  let q : Site := ⟨N, S, M, ws, 0, N, 0, N, 8 * N + 9, 100, DynLIS.CubeOuter.lg N, DynLIS.CubeOuter.lg N⟩
  let mut Zs : Array (List (Int × Int)) := #[list on]
  let mut D := (quadBuildT K₀ q 0 (list on)).val
  for s in [1:events + 1] do
    let i ← pick 0 (N - 1)
    let up := !on[i]!
    on := on.set! i up
    Zs := Zs.push (list on)
    D := (quadEventT K₀ q s up all[i]! D).val
  for e in D.tri.part.entries do
    if e.term.kind.isHigh then
      st := { st with cells := st.cells + 1 }
      match D.tri.cell e, (D.fast.get e.id).val with
      | some (.high c), some E =>
        st := { st with layers := st.layers + c.lays.length }
        for v in (((List.range (events + 1)).filterMap fun s => c.log.peek s).flatten) do
          st := if v.VA.isEmpty && v.VC.isEmpty then { st with noChange := st.noChange + 1 } else { st with changes := st.changes + 1 }
        for γ in (D.layersT e).val do
          let some l := c.lays[(γ : Nat)]? | continue
          for s in [0:events + 1] do
            for _ in [0:asks] do
              let x : Int := e.term.l + (← pick 0 (e.term.h - e.term.l).toNat)
              let j : Int := e.term.v + (← pick 0 (e.term.w - e.term.v).toNat)
              let Z := Zs[s]!
              let ps := l.ps.toList.filter fun p => x ≤ p.2 && p.2 ≤ j
              let best := ps.foldl (fun o p => Rates.maxO o (some (chain Z (0, x) p + chain Z p (N, j)))) none
              let got := (D.nearT K₀ q e s γ x j).val
              let sel := (((E.log.at_ s).val.getD [])[(γ : Nat)]?).getD ⟨0, none, none, [], 0⟩
              let tree := sel.low.isSome || sel.up.isSome
              st := { st with asks := st.asks + 1, wrong := st.wrong + (if got = best then 0 else 1), old := st.old + (if s < events then 1 else 0), tree := st.tree + (if tree then 1 else 0),
                              pending := st.pending + (if tree && !sel.log.isEmpty then 1 else 0), none_ := st.none_ + (if best.isNone then 1 else 0) }
              for w in [1, 2, 3, 4] do
                if wrongAsk K₀ w q c E s events γ x j ≠ best then st := { st with bad := st.bad.set! w (st.bad[w]! + 1) }
      | _, _ => st := { st with wrong := st.wrong + 1000 }
  return st

/-- `T`: the settings `(points, S, M, width of the disorder, events)`. -/
def run (T : Array (Nat × Nat × Nat × Nat × Nat)) (rounds seed asks : Nat) : Stat := Id.run do
  let mut g := mkStdGen seed
  let mut st : Stat := {}
  for i in [0:rounds] do
    let (N, S, M, w, ev) := T[i % T.size]!
    let (s, g') := (one N S M w ev asks st).run g
    st := s; g := g'
  return st

/-- Mostly `r ≤ D`: one layer is enumerated. -/
def low := #[(40, 6, 2, 5, 5), (60, 8, 2, 6, 7), (50, 4, 2, 8, 3), (72, 6, 3, 9, 5)]
/-- Mostly `r > D`: the two trees, lists that wait, and new trees. -/
def wide := #[(100, 12, 2, 40, 6), (80, 10, 2, 40, 5), (90, 12, 2, 25, 6), (100, 14, 2, 30, 7)]

def show_ (T : Array (Nat × Nat × Nat × Nat × Nat)) (rounds seed asks : Nat) : IO Unit := do
  let a ← IO.monoMsNow
  let r := run T rounds seed asks
  IO.println s!"{repr r}"
  let b ← IO.monoMsNow
  IO.println s!"{b - a} ms"

#eval! show_ wide 4 1 2
#eval! show_ low 4 1 1

end RangeLIS.Curve.Few.Test
