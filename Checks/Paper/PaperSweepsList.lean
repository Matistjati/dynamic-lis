import RangeLIS.PaperText.SweepText

/-!
# `startW`, `editT`, `rangeW` run against a plain list (tests only)

After every operation: the array, changed only by the returned assignments, is `arrW` of the state; the position of every place holds its content, positions grow; the values of the array are those of the list; never more assignments than positions.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep.Test2
open RangeLIS.PaperText Steps Gap
open RangeLIS.PaperText.XGap (Edit readM)

def lcg (x : ℕ) : ℕ := (x * 1103515245 + 12345) % 2147483648

/-- `plant`: 1: the first assignment of every operation is lost; 2: every assignment goes one position too far.  (To lose the last one is harmless: it writes "empty" at the end of a page.) -/
def run (n n0 seed steps : ℕ) (plant : ℕ) : IO Unit := do
  let mut ref : List (Option ℤ) := (List.range n0).map fun x => if x % 3 = 1 then none else some ((x * 7 % 11 : ℕ) : ℤ)
  let mut G := (startW n ref).val
  let mut a := (arrW G).val
  let N := sizeW n
  let mut sd := seed
  let mut bad := 0
  let mut cnt := (0, 0, 0, 0, 0)
  let mut maxW := 0
  let mut maxC := 0
  for _ in List.range steps do
    sd := lcg sd
    let v := sd / 65536
    sd := lcg sd
    let i := sd / 65536 % (ref.length + 1)
    let c : Option ℤ := if v / 100 % 4 = 0 then none else some ((v / 7 % 9 : ℕ) - 4 : ℤ)
    let e : Edit := if v % 100 < 45 then .ins i c else if v % 100 < 75 then .del i else .set i c
    let no := e.after n ref = ref
    cnt := (cnt.1 + (if v % 100 < 45 then 1 else 0), cnt.2.1 + (if 45 ≤ v % 100 ∧ v % 100 < 75 then 1 else 0), cnt.2.2.1 + (if 75 ≤ v % 100 then 1 else 0), cnt.2.2.2.1 + (if no then 1 else 0), cnt.2.2.2.2 + (if ref.length = n then 1 else 0))
    let R := editT G e
    let ms := R.val.2.map readM
    let ms := if plant = 1 then ms.drop 1 else if plant = 2 then ms.map (fun m => (m.1 + 1, m.2)) else ms
    a := opsApply a ms
    ref := e.after n ref
    G := R.val.1
    maxW := max maxW ms.length
    maxC := max maxC R.cost
    let ps := (List.range ref.length).map fun l => (rangeW G l l).val
    let qs := ps.filterMap fun o => o.map Prod.fst
    let ok := a = (arrW G).val ∧ a.length = N ∧ vals a = vals ref ∧ qs.length = ref.length ∧ qs.map (fun p => a[p]?) = ref.map some ∧ (qs.zip (qs.drop 1)).all (fun p => p.1 < p.2) = true ∧ ms.length ≤ N
    unless ok do bad := bad + 1
  IO.println s!"n={n} n0={n0} N={N} steps={steps} plant={plant}: bad={bad} (ins, del, set, no change, full)={cnt} maxwrites={maxW} maxcost={maxC} end length {ref.length}"

#eval run 1 0 1 60 0
#eval run 3 3 2 80 0
#eval run 9 5 3 100 0
#eval run 40 38 4 60 0
#eval run 9 5 3 100 1
#eval run 9 5 3 100 2

end RangeLIS.PaperText.Sweep.Test2
