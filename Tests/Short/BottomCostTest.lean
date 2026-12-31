import RangeLIS.Short.BottomDefs
import Tests.Short.ClockTest

/-!
# A cost check of the bottom unit that can fail

Counted runs of the real program `bottom` with sizes set by hand.  Each command is compared with a bound of its own, made from the lines of the program (`eventB`): the list is edited once; there is **one** call for static scores; for each source and for each step of a leg at most two searches; one index for the present and the saved rectangles.
The bound takes nothing from the state of the program under test but its points: the numbers of rectangles, now and at the last save, are those of `legRectsT` for the points, and must be at most `2m` (lem:static-index (b)); this is checked, too.
**Prices of library calls are measured, not fitted**: `scoresT` for the present points once, the dearest read, and `rectsT` for one rectangle.  So the check counts calls and lengths of lists; it does not check the library.

The mutants are in `BottomCostMutants.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Bottom.CostTest

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve (rectsT Rect)
open RangeLIS.Short.LegRects (scoresT legRead legRectsT)

def lg (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- `N` rectangles in an index: `N + 1` times the price of one, and for each of the `8 N` entries of the three sweeps a merge sort (`12 lg + 18`) and a table with `lg` levels. -/
def indexB (s : BSt) (N : ℕ) : ℕ :=
  let r₁ := s.G.i₀ + s.p - 1
  (N + 1) * (rectsT s.G.i₀ r₁ s.G.I.d s.G.I.e [(⟨s.G.i₀, r₁, s.G.I.d + 1, s.G.I.e⟩, 1)]).cost + 8 * N * (15 * lg (4 * N) + 18)

/-- The dearest read of a leg. -/
def readB (s : BSt) (Z : List PaperText.Below.Pt) : ℕ :=
  let R := (scoresT Z s.G.src s.G.I.a s.G.I.b s.G.I.d s.G.I.e).val
  ((List.range s.p).map fun i : ℕ => ((List.range 9).map fun j : ℕ =>
    let h := (s.src.getD i (0, 0)).2
    (legRead R s.p s.G.I.a s.G.I.b s.G.I.d s.G.i₀ (s.G.i₀ + i) (h + (s.G.I.e - h) * j / 8)).cost).foldl max 0).foldl max 0

/-- The number of rectangles of the legs for the points `Z`. -/
def rectsOf (s : BSt) (Z : List PaperText.Below.Pt) : ℕ := (legRectsT Z s.G.src s.G.I.a s.G.I.b s.G.I.d s.G.I.e s.G.i₀).val.2.length

/-- `legRectsT` with `R` rectangles: one structure of static scores; the names; for each source two searches that end, and one for each step; a search asks for at most `lg n + 2` differences of two reads; a step is written, and copied twice. -/
def legsB (s : BSt) (Z : List PaperText.Below.Pt) (R : ℕ) : ℕ :=
  let asks := lg (s.G.I.e - s.G.I.d).toNat + 2
  (scoresT Z s.G.src s.G.I.a s.G.I.b s.G.I.d s.G.I.e).cost + 2 * (s.p + 1) + (R + 2 * s.p) * (asks * (2 * readB s Z + 3) + 6)

/-- **The bound of a command**; `R₀`: the rectangles at the last save. -/
def bound (s : BSt) (R₀ : ℕ) : Cmd → ℕ
  | .event v =>
    let Z := Clock.onePt s.Z v
    let R := rectsOf s Z
    if 2 * Z.length < R then 0 else (s.Z.length + 1) + legsB s Z R + (R₀ + 1) + (R + 1) + indexB s (R + R₀)
  | _ => 1

/-! ### Runs -/

/-- Commands, refused, worst excess, commands with rectangles, most rectangles, largest share of the bound in percent. -/
def bill (act : Option BSt → Cmd → Steps (Option BSt)) (n p len : ℕ) : List ℕ := Id.run do
  let P := (Clock.Test.points n 5).filter fun c => c.1 % 4 ≠ 0
  let src : List PaperText.Below.Pt := (List.range p).map fun i : ℕ => ((n - i * (n / p) : ℕ), ((i * (n / p) : ℕ) : ℤ))
  let G : Given := ⟨⟨n, 16, 1⟩, ⟨n, n, #[]⟩, ⟨false, 0, n, 0, n, 0⟩, P, src, 5, 1, 0⟩
  let mut st := (birthT G).val
  let mut R₀ := (st.map fun s => rectsOf s P).getD 0
  let mut q := (0, 0, 0, 0, 0, 0)
  let mut D := 0
  for v in Clock.Test.events n n 0 len 11 P do
    D := D + 1
    for c in Cmd.event v :: if D % 4 = 0 then [.finish, .renew] else [] do
      match st with
      | none => pure ()
      | some s =>
        let r := act st c
        let B := bound s R₀ c
        let rs := (r.val.map fun t => t.cur.2.length).getD 0
        q := (q.1 + 1, q.2.1 + (if r.cost ≤ B then 0 else 1), max q.2.2.1 (r.cost - B), q.2.2.2.1 + (if 0 < rs then 1 else 0), max q.2.2.2.2.1 rs, max q.2.2.2.2.2 (100 * r.cost / B))
        st := r.val
        if c.isRenew then R₀ := rectsOf s s.Z
  return [q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2]

def accept (l : List (ℕ × ℕ)) : IO Unit := for x in l do
  let q := bill actT x.1 x.2 8
  IO.println s!"right {x}: [commands, refused, worst excess, with rectangles, most rectangles, percent of the bound] = {q}"
  if q.getD 1 1 ≠ 0 then throw (IO.userError "THE RIGHT PROGRAM IS REFUSED")
  if q.getD 3 0 = 0 then throw (IO.userError "THE RUN IS VACUOUS")

#eval accept [(16, 4), (32, 8), (64, 16), (64, 32), (128, 8)]

end RangeLIS.Short.Bottom.CostTest
