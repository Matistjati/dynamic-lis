module

public import Tests.Lib.CorridorUtil
public import RangeLIS.Corridor.ValJob
public meta import Tests.Lib.CorridorUtil
public meta import RangeLIS.Corridor.ValJob

/-!
# Test: `RunsAlgStmt` and `JobStmt` by brute force on the real definitions, and the axioms (about 20 s)

Not for `RangeLIS.lean`. The first `#eval` must report `bad := 0` and `badRuns := 0`. The other two use a wrong selector (the search
for the switch ends too early) and must report `bad > 0`. `late`: starts behind the first run; `ties`: starts with several best ends;
`nones`: intervals without an end; `chooseMulti`: calls of `choose` with several runs, in changed order.
-/

@[expose] public section

namespace V1Test
open RangeLIS RangeLIS.Corridor RangeLIS.Corridor.Alg RangeLIS.Steps Smoke.Corridor

def upto (lo hi : ℕ) : List ℕ := List.range' lo (hi + 1 - lo)

def runAt : List Run → ℕ → ℤ
  | [], _ => 0
  | r :: l, z => if z ≤ r.hi then r.val else runAt l z

/-- best value, least place, number of places -/
def bestOf (f : ℕ → ℤ) (lo hi : ℕ) : Option (ℤ × ℕ) × ℕ :=
  (upto lo hi).foldl (fun (m, c) z => match m with
    | none => (some (f z, z), 1)
    | some p => if p.1 < f z then (some (f z, z), 1) else (some p, if f z = p.1 then c + 1 else c)) (none, 0)

/-- `mkSel` with another end of the search. -/
def mkSelM (S : Split) (y : ℕ) (e : Sel → ℕ) : ℕ → List Run → Sel
  | 0, _ => default
  | _ + 1, [] => default
  | _ + 1, [r] => .one r
  | fuel + 1, r :: s :: l =>
    let rs := r :: s :: l
    let a := mkSelM S y e fuel (rs.take (rs.length / 2))
    let b := mkSelM S y e fuel (rs.drop (rs.length / 2))
    .two (TreeAlg.searchS (selBeats S y a b) 0 (e a)).val a.lo b.hi a b

/-- Cover `lo, …, hi` by random runs. -/
def rndRuns (s lo hi : ℕ) : List Run × ℕ :=
  let (ds, s) := draws s (hi + 1 - lo) 0 7
  let zs := (upto lo hi).zip ds
  (zs.foldr (fun (z, d) l => match l with
    | [] => [⟨z, z, (d / 2 : ℕ) - 1⟩]
    | r :: l => if d % 2 = 0 then ⟨z, r.hi, r.val⟩ :: l else ⟨z, z, (d / 2 : ℕ) - 1⟩ :: r :: l) [], s)

def showsB (rs : List Run) (f : ℕ → ℤ) (lo hi : ℕ) : Bool :=
  (rs.flatMap fun r => upto r.lo r.hi) == upto lo hi && rs.all (fun r => r.lo ≤ r.hi) && (upto lo hi).all fun x => runAt rs x == f x

structure R where
  jobs : ℕ := 0
  multi : ℕ := 0
  late : ℕ := 0
  ties : ℕ := 0
  nones : ℕ := 0
  some' : ℕ := 0
  chooseMulti : ℕ := 0
  bad : ℕ := 0
  runsChecked : ℕ := 0
  joined : ℕ := 0
  badRuns : ℕ := 0
  deriving Repr

def go (e : Option (Sel → ℕ)) (seed rounds : ℕ) : R := Id.run do
  let mut s := seed; let mut r : R := {}
  for _ in [0:rounds] do
    s := rng s; let n := draw s 1 9
    let (hu, s1) := draws s (draw (rng s) 0 n) 1 n; let (hw, s2) := draws s1 (draw (rng s1) 0 n) 1 n; s := rng s2
    let u := hu.eraseDups; let w := hw.eraseDups
    let A := tab n u; let B := tab n w
    let (l, s3) := draws s 4 0 n; s := rng s3
    let l := l.mergeSort
    let g := fun i => l.getD i 0
    -- x0 ≤ z0, x1 ≤ z1
    let bx : Box := if s / 65536 % 2 = 0 then ⟨g 0, g 1, g 2, g 3⟩ else ⟨g 0, g 2, g 1, g 3⟩
    s := rng s; let y := draw s bx.z1 n
    let (rs, s4) := rndRuns s bx.z0 bx.z1; s := rng s4
    let q : Req := ⟨bx, y, rs⟩
    let S := (splitBuild u w).val
    let J : Job := match e with
      | none => (mkJob S q).val
      | some e => ⟨q, mkSelM S y e (Nat.log 2 rs.length + 2) rs⟩
    r := { r with jobs := r.jobs + 1, multi := r.multi + if rs.length > 2 then 1 else 0 }
    for x in upto bx.x0 bx.x1 do
      let F := fun z => look A x z + look B z y + runAt rs z
      let (b, c) := bestOf F (max x bx.z0) bx.z1
      if c > 1 then r := { r with ties := r.ties + 1 }
      if some (J.top S x).val ≠ b then r := { r with bad := r.bad + 1 }
      let k := (J.sel.pick x).val
      let z := (b.getD (0, 1000)).2
      if ! (k.lo ≤ z && z ≤ k.hi && rs.any fun t => t.lo == k.lo && t.hi == k.hi && t.val == k.val) then r := { r with bad := r.bad + 1 }
      if (rs.headD ⟨0, 0, 0⟩).hi < x ∧ rs.length > 1 then r := { r with late := r.late + 1 }
      for lo in [0:n + 2] do
        for hi in [0:n + 2] do
          let (b, _) := bestOf F (max (max x lo) bx.z0) (min hi bx.z1)
          if (J.best S x lo hi).val ≠ b then r := { r with bad := r.bad + 1 }
          if b.isNone then r := { r with nones := r.nones + 1 } else r := { r with some' := r.some' + 1 }
      -- choose
      let L := max x bx.z0
      s := rng s; let lo := draw s L bx.z1
      s := rng s; let hi := draw s lo bx.z1
      let (fs, s5) := rndRuns s lo hi; s := rng s5
      let gs := if s % 2 = 0 then fs.reverse ++ fs.take 1 else fs.rotate 1
      let (b, _) := bestOf (fun z => F z + runAt fs z) lo hi
      if (choose S ⟨J, x⟩ gs).val ≠ b then r := { r with bad := r.bad + 1 }
      if fs.length > 1 then r := { r with chooseMulti := r.chooseMulti + 1 }
    -- runs
    let (rs', s6) := rndRuns s bx.z0 bx.z1; s := rng s6
    let jn := (joinRuns rs).val
    let pl := (plusRuns rs rs').val
    r := { r with runsChecked := r.runsChecked + 1, joined := r.joined + if jn.length < rs.length then 1 else 0 }
    unless showsB jn (runAt rs) bx.z0 bx.z1 ∧ (jn.zip jn.tail).all (fun p => p.1.val != p.2.val) ∧
      showsB pl (fun x => runAt rs x + runAt rs' x) bx.z0 bx.z1 do r := { r with badRuns := r.badRuns + 1 }
    let up := s % 2 = 0
    let mf := fun x : ℕ => if up then runAt rs' bx.z0 + (((upto bx.z0 x).map fun t => (runAt rs' t).toNat).sum : ℕ)
      else - (((upto bx.z0 x).map fun t => (runAt rs' t).toNat).sum : ℕ)
    let mr := (monoRuns (fun x => do tick; return mf x) (bx.z1 + 1 - bx.z0) bx.z0 (bx.z1 + 1)).val
    unless showsB mr mf bx.z0 bx.z1 do r := { r with badRuns := r.badRuns + 1 }
  return r

#eval go none 7 1500
#eval go (some fun a => a.lo + 1) 7 300
#eval go (some fun a => a.hi) 7 300

end V1Test
