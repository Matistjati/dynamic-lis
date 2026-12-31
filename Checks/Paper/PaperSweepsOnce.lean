import RangeLIS.PaperText.SweepText

/-!
# `editT` writes each position once (tests only)

`onceS` against the same assignments made one after the other, with planted double positions. After every operation: the array, changed only by the returned assignments, is `arrW` of the state; the position of every place holds its content, positions grow; the values of the array are those of the list; never more assignments than positions.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep.TestOnce
open RangeLIS.PaperText Steps Gap
open RangeLIS.PaperText.XGap (Edit readM)

def lcg (x : ℕ) : ℕ := (x * 1103515245 + 12345) % 2147483648

/-- Random assignments with many double positions to an array of `N` cells. `plant`: 1: nothing is taken out; 2: the first assignment for a position is kept, not the last. -/
def once (N len seed steps plant : ℕ) : IO Unit := do
  let mut sd := seed
  let mut badA := 0
  let mut badN := 0
  let mut dbl := 0
  for _ in List.range steps do
    let a : List (Option ℤ) := (List.range N).map fun x => some (x : ℤ)
    let mut ms : Moves := []
    for _ in List.range len do
      sd := lcg sd
      let p := sd / 65536 % N
      sd := lcg sd
      let v := sd / 65536
      ms := (p, if v % 5 = 0 then none else some ((v % 1000 : ℕ) + 1000 : ℤ)) :: ms
    let d := Nat.log 2 N + 1
    let w := if plant = 1 then ms else if plant = 2 then (onceS d ms.reverse).val else (onceS d ms).val
    if ¬ (ms.map Prod.fst).Nodup then dbl := dbl + 1
    if opsApply a (w.map readM) ≠ opsApply a (ms.map readM) then badA := badA + 1
    if ¬ ((w.map Prod.fst).Nodup ∧ w.length ≤ ms.length ∧ (onceS d ms).cost ≤ (3 * d + 2) * ms.length + 2) then badN := badN + 1
  IO.println s!"once N={N} len={len} steps={steps} plant={plant}: bad={badA + badN} (with doubles {dbl}, wrong array {badA}, double position or cost {badN})"

/-- `plant = 1`: the first assignment of every operation is made twice: the array stays right, only the count of positions can see it. -/
def run (n n0 seed steps plant : ℕ) : IO Unit := do
  let mut ref : List (Option ℤ) := (List.range n0).map fun x => if x % 3 = 1 then none else some ((x * 7 % 11 : ℕ) : ℤ)
  let mut G := (startW n ref).val
  let mut a := (arrW G).val
  let mut sd := seed
  let mut badA := 0
  let mut badN := 0
  let mut before := 0
  let mut top := (0, 0)
  for _ in List.range steps do
    sd := lcg sd
    let v := sd / 65536
    sd := lcg sd
    let i := sd / 65536 % (ref.length + 1)
    let c : Option ℤ := if v / 100 % 4 = 0 then none else some ((v / 7 % 9 : ℕ) - 4 : ℤ)
    let e : Edit := if v % 100 < 45 then .ins i c else if v % 100 < 75 then .del i else .set i c
    let W := (editW G e).val.2
    let R := (editT G e).val
    let ms := if plant = 1 then R.2.take 1 ++ R.2 else R.2
    if ¬ (W.map Prod.fst).Nodup then before := before + 1
    top := (max top.1 W.length, max top.2 ms.length)
    a := opsApply a (ms.map readM)
    ref := e.after n ref
    G := R.1
    if ¬ (a = (arrW G).val ∧ vals a = vals ref) then badA := badA + 1
    if ¬ (ms.map Prod.fst).Nodup then badN := badN + 1
  IO.println s!"list n={n} n0={n0} steps={steps} plant={plant}: bad={badA + badN} (wrong array {badA}, operations with a double position {badN}, of editW {before}; most assignments (editW, editT)={top})"

#eval once 1 3 1 50 0
#eval once 7 12 2 300 0
#eval once 64 40 3 200 0
#eval once 64 40 3 200 1
#eval once 64 40 3 200 2
#eval run 1 0 1 60 0
#eval run 9 5 3 100 0
#eval run 40 38 4 60 0
#eval run 40 38 4 60 1

end RangeLIS.PaperText.Sweep.TestOnce
