import RangeLIS.PaperText.UniformSpaceRun
import RangeLIS.PaperText.UniformGrowCube
import RangeLIS.PaperText.UniformSpace
import RangeLIS.PaperText.UniformGrow
import RangeLIS.PaperText.UniformIndel
/-! The programs `numsT`, `lineT`, `spaceN`, `slotT` that compute the parameters of paper 1 (`RangeLIS/PaperText/Uniform*.lean`), against search.  Each test returns (cases, wrong).  Two planted errors: the wrong `q`, and the period for `p + 1`, must give wrong answers.  A test, not a proof. -/
open RangeLIS RangeLIS.PaperText RangeLIS.PaperText.Cube RangeLIS.PaperText.Cube.Uniform
def cbrt (n : ℕ) : ℕ := ((List.range (n+2)).find? fun x => n ≤ x^3).getD 0
def lgg (n : ℕ) : ℕ := DynLIS.CubeOuter.lg n
/-- (tests, wrong) -/
def tst (d : ℕ) : ℕ × ℕ := Id.run do
  let mut c := 0; let mut w := 0
  for n in List.range 400 do
    if n = 0 then continue
    for q in [1,7] do
      for U in [0,5,1000] do
        let k := (numsT 3 2 (q+d) n U).val
        let S := max 2 (cbrt n)
        let b := ((List.range 64).find? fun x => 1600*S^2 ≤ 2^x).getD 0
        c := c+1
        if !(k.S == S && k.Q == q*lgg n && k.b == b && k.N == 4*S*(q*lgg n)+S+2 && 0 < k.g && 0 < k.τ && k.h == Nat.log 2 (S^2) + 1 && k.p == 2^k.h) then w := w+1
  return (c,w)
/-- the period ⌈(n+1)^(p/r)⌉ by search -/
def per (p r n : ℕ) : ℕ := ((List.range (n+3)).find? fun x => (n+1)^p ≤ x^r).getD 0
def tst2 (d : ℕ) : ℕ × ℕ := Id.run do
  let mut c := 0; let mut w := 0
  for n in List.range 300 do
    for r in [1,2,3,5] do
      for p in List.range (r+1) do
        c := c+1
        if (RangeLIS.PaperText.B.lineT 10 (p+d) r n).val != (if n < 10 then 1 else per p r n) then w := w+1
  return (c,w)
def tst3 : ℕ × ℕ := Id.run do
  let mut c := 0; let mut w := 0
  for n in List.range 400 do
    for q in [1,7] do
      c := c+1
      let T := max 5 (((List.range (n+5)).find? fun x => n+4 ≤ x^3).getD 0)
      let lo := Nat.log 2 (T^2)
      let R := 32*((Nat.log 2 (n+3) + 1)*q)
      let up := fun y => ((List.range 64).find? fun x => y ≤ 2^x).getD 0
      let k := (spaceN q n).val
      if (k.T,k.R,k.w,k.fuel,k.pows.toList) != (T,R,up (800*(T*2^lo)),DynLIS.CubeOuter.O6.fuelOf T (T^2) R 1,(List.range (lo+1)).map fun j => 2^up (800*(T*2^j))) then w := w+1
  return (c,w)
def tst4 : ℕ × ℕ := Id.run do
  let mut c := 0; let mut w := 0
  for n in List.range 3000 do
    c := c+1
    if (slotT n).val != RangeLIS.Gap.slotN n then w := w+1
  return (c,w)
#eval show IO Unit from do
  let a := tst 0; let b := tst2 0; let c := tst3; let d := tst4; let x := tst 1; let y := tst2 1
  unless a.2 + b.2 + c.2 + d.2 = 0 do throw (IO.userError s!"wrong: {a} {b} {c} {d}")
  unless 0 < x.2 ∧ 0 < y.2 do throw (IO.userError s!"planted and not found: {x} {y}")
  IO.println s!"PAPER UNIFORM OK: {a.1} + {b.1} + {c.1} + {d.1} cases, 0 wrong; 2 planted errors found ({x.2}, {y.2} wrong)"
