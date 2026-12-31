module

public import Tests.Lib.CorridorUtil
public import RangeLIS.Corridor.ValConv
public meta import Tests.Lib.CorridorUtil
public meta import RangeLIS.Corridor.ValConv

/-! Brute force for `ConvStmt` and the bound on the number of runs, with two wrong variants. -/

@[expose] public section

namespace V9Test
open RangeLIS RangeLIS.Corridor RangeLIS.Corridor.Alg RangeLIS.Steps Smoke.Corridor

def upto (lo hi : ℕ) : List ℕ := List.range' lo (hi + 1 - lo)

def runAt : List Run → ℕ → ℤ
  | [], _ => 0
  | r :: l, z => if z ≤ r.hi then r.val else runAt l z

/-- The best value and its least place. -/
def bestOf (f : ℕ → ℤ) (lo hi : ℕ) : ℤ × ℕ :=
  (upto lo hi).foldl (fun p z => if p.1 < f z then (f z, z) else p) (f lo, lo)

/-- Cover `lo, …, hi` by random runs; neighbours may have equal values. -/
def rndRuns (s lo hi : ℕ) : List Run × ℕ :=
  let (ds, s) := draws s (hi + 1 - lo) 0 7
  ((((upto lo hi).zip ds).foldr (fun (z, d) l => match l with
    | [] => [⟨z, z, (d / 2 : ℕ) - 1⟩]
    | r :: l => if d % 2 = 0 then ⟨z, r.hi, r.val⟩ :: l else ⟨z, z, (d / 2 : ℕ) - 1⟩ :: r :: l) []), s)

def showsB (rs : List Run) (f : ℕ → ℤ) (lo hi : ℕ) : Bool :=
  (rs.flatMap fun r => upto r.lo r.hi) == upto lo hi && rs.all (fun r => r.lo ≤ r.hi) && (upto lo hi).all fun x => runAt rs x == f x

/-- `convGo` without the search for `m`, or with the start `x1` left out. -/
def convGoM (short : Bool) (S : Split) (J : Job) : List Run → ℕ → List Run
  | [], _ => []
  | h :: hs, l =>
    let e := (TreeAlg.searchS (fun i => do let r ← J.sel.pick i; return decide (h.lo < r.lo)) l (J.box.x1 + if short then 0 else 1)).val
    let m := if short then (TreeAlg.searchS (fun i => do let f ← splitBest S i J.y i J.y; return decide (h.lo ≤ f.2)) l e).val else l
    (monoRuns (convVal S J.y h) (m - l) l m).val ++ (monoRuns (convVal S J.y h) (e - m) m e).val ++ convGoM short S J hs e

structure R where
  jobs : ℕ := 0
  /-- a winning run with both sides nonempty, only the left side, only the right side; a run without a start -/
  both : ℕ := 0
  left : ℕ := 0
  right : ℕ := 0
  loser : ℕ := 0
  late : ℕ := 0
  breaksSeen : ℕ := 0
  /-- the number of runs is `breaks + 1 + k` with `k > 0`, and the largest `k` over the number of runs -/
  extra : ℕ := 0
  tight : ℕ := 0
  bad : ℕ := 0
  badLen : ℕ := 0
  deriving Repr

def go (mut' : Option Bool) (seed rounds : ℕ) : R := Id.run do
  let mut s := seed; let mut r : R := {}
  for _ in [0:rounds] do
    s := rng s; let n := draw s 1 10
    let (hu, s1) := draws s (draw (rng s) 0 n) 1 n; let (hw, s2) := draws s1 (draw (rng s1) 0 n) 1 n; s := rng s2
    let u := hu.eraseDups; let w := hw.eraseDups
    let x0 := draw s 0 (n / 2); s := rng s
    let z0 := draw s x0 n; s := rng s
    let z1 := draw s z0 n; s := rng s
    let x1 := draw s x0 z1; s := rng s
    let y := draw s z1 n; s := rng s
    let (rs, s3) := rndRuns s z0 z1; s := s3
    let q : Req := ⟨⟨x0, x1, z0, z1⟩, y, rs⟩
    let S := (splitBuild u w).val
    let J := (mkJob S q).val
    let Tu := tab n u; let Tw := tab n w
    let g := fun x z => look Tu x z + look Tw z y
    let F := fun x => (bestOf (fun z => g x z + runAt rs z) (max x z0) z1).1 - (bestOf (g x) x y).1
    let out := match mut' with
      | none => (J.convert S).val
      | some b => convGoM b S J rs x0
    let br := ((List.range' x0 (x1 - x0)).filter fun x => F x != F (x + 1)).length
    r := { r with jobs := r.jobs + 1, breaksSeen := r.breaksSeen + br }
    if x1 > z0 then r := { r with late := r.late + 1 }
    for h in rs do
      let won := (upto x0 x1).filter fun i => let z := (bestOf (fun z => g i z + runAt rs z) (max i z0) z1).2; h.lo ≤ z && z ≤ h.hi
      let a := won.filter fun i => (bestOf (g i) i y).2 < h.lo
      if won.isEmpty then r := { r with loser := r.loser + 1 }
      else if a.isEmpty then r := { r with right := r.right + 1 }
      else if a.length = won.length then r := { r with left := r.left + 1 }
      else r := { r with both := r.both + 1 }
    unless showsB out F x0 x1 do r := { r with bad := r.bad + 1 }
    unless out.length ≤ 2 * rs.length + br do r := { r with badLen := r.badLen + 1 }
    if out.length = 2 * rs.length + br then r := { r with tight := r.tight + 1 }
    if out.length > br + 1 then r := { r with extra := r.extra + 1 }
  return r

#eval go none 1 20000
#eval go (some false) 1 5000
#eval go (some true) 1 5000

end V9Test
