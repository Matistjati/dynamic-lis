import RangeLIS.Short.LegRectsDefs

/-!
# lem:static-index (b): the program against brute force

Random points and sources; two sources may have the same slot.  Printed: cases, wrong entries, cases with more than `2m` rectangles, cases where the bound `2m` is reached with `m ≥ 2`, rectangles in all, negative ones, steps, sizes `1 + m + p`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.LegRects.Test

open WaveLIS (Point score)
open RangeLIS.Curve (rectSum)

def next (g : ℕ) : ℕ := (g * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
def draw (m : ℕ) : StateM ℕ ℕ := do modifyThe ℕ next; let g ← getThe ℕ; return (g / 2 ^ 20) % m

def shuffle (n : ℕ) : StateM ℕ (Array ℕ) := do
  let mut a := Array.range n
  for i in [0:n] do
    let j := i + (← draw (n - i))
    a := a.swapIfInBounds i j
  return a

/-- `(wrong entries, too many, tight, rectangles, negative, steps, size)` -/
def try1 : StateM ℕ (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := do
  let n := 1 + (← draw 9)
  let q ← shuffle n
  let keep := 1 + (← draw 5)
  let mut Z : List Point := []
  for i in [0:n] do if (← draw 5) < keep then Z := Z ++ [((i : ℤ) + 1, (q.getD i 0 : ℤ) + 1)]
  let mut ps : List Point := []
  let mut x := n
  for h in [0:n + 1] do
    if (← draw 2) = 0 then
      x := x - (← draw 3)
      ps := ps ++ [((x : ℤ), (h : ℤ))]
  let r := legRectsT Z ps 0 n 0 n 5
  let mut bad := 0
  let mut k : ℤ := 5
  for v in ps do
    for z in [0:n + 1] do
      let t := if v.2 ≤ z then score Z v (n, z) else 0
      if rectSum r.val.2 k z ≠ t then bad := bad + 1
      if v.2 ≤ z then if (legRead r.val.1 ps.length 0 n 0 5 k z).val ≠ t then bad := bad + 1
    k := k + 1
  let l := r.val.2.length
  return (bad, if 2 * Z.length < l then 1 else 0, if l = 2 * Z.length ∧ 2 ≤ Z.length then 1 else 0, l, r.val.2.countP (fun x => decide (x.2 < 0)), r.cost, 1 + Z.length + ps.length)

def many (g n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := Id.run do
  let mut st := g
  let mut t := (0, 0, 0, 0, 0, 0, 0)
  for _ in [0:n] do
    let (r, g') := try1 st
    st := g'
    t := (t.1 + r.1, t.2.1 + r.2.1, t.2.2.1 + r.2.2.1, t.2.2.2.1 + r.2.2.2.1, t.2.2.2.2.1 + r.2.2.2.2.1, t.2.2.2.2.2.1 + r.2.2.2.2.2.1, t.2.2.2.2.2.2 + r.2.2.2.2.2.2)
  return t

#eval many 3 1500

end RangeLIS.Short.LegRects.Test
