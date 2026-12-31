import RangeLIS.Short.OldRowProg

/-!
# Old rows (lem:old-row): the program against brute force

Random cases, run with a live maximum that is a plain list of weights.  Printed: cases, wrong answers, in how many cases one chosen pair of requests is disjoint as in case 2 (both directions), steps, sizes.  Repeated trials are not counted.
-/

set_option autoImplicit false

namespace RangeLIS.Short.OldRow.Test

open RangeLIS.Curve (Solver Piece)

/-- Pseudo-random numbers. -/
def next (g : ℕ) : ℕ := (g * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
def draw (m : ℕ) : StateM ℕ ℕ := do modify next; return ((← get) / 2 ^ 20) % m
def drawI (l h : ℤ) : StateM ℕ ℤ := do return l + (← draw (h - l + 1).toNat)

/-- An entry of a row, and of a table. -/
def at1 (r : Array ℤ) (i : ℕ) : ℤ := r.getD i 0
def at2 (r : Array (Array ℤ)) (i s : ℕ) : ℤ := (r.getD i #[]).getD s 0

structure Case where
  (N b : ℕ)
  (H D : Array (Array ℤ))

def bestOf (r : Array ℤ) : ℤ := Id.run do
  let mut x := 0
  for i in [0:r.size] do if (at1 r (x)) < (at1 r (i)) then x := i
  return x

def sorted (up : Bool) (l : Array ℤ) : Array ℤ := l.qsort fun a b => if up then a < b else b < a

def gen : StateM ℕ Case := do
  let N := 4 + (← draw 30)
  let b := 1 + (← draw 16)
  let mut base : Array ℤ := #[0]
  for _ in [1:N] do base := base.push (base.back! + (← drawI (-1) 1))
  if (← draw 10) < 5 then
    let l := N / 3
    let m ← drawI 1 6
    base := (Array.range N).map fun s => if s < l then 0 else if N - l ≤ s then -m else -m - 4
    if (← draw 2) = 0 then base := base.reverse
  let mut H := Array.replicate b base
  for _ in [0:← draw 9] do
    let t ← draw N
    let mut c : Array ℤ := #[]
    for _ in [0:b] do c := c.push (← drawI (-2) 2)
    c := sorted true c
    H := H.mapIdx fun i r => r.mapIdx fun s v => if t ≤ s then v + (at1 c (i)) else v
  let mut D := Array.replicate b (Array.replicate N (0 : ℤ))
  for _ in [0:← draw 10] do
    let t ← draw N
    let u := if (← draw 2) = 0 then 1 else -1
    D := D.map fun r => r.mapIdx fun s v => if t ≤ s then v + u else v
  for _ in [0:← draw 6] do
    let u := if (← draw 3) = 0 then -1 else 1
    let mut t : Array ℤ := #[]
    for _ in [0:b] do t := t.push (← draw N)
    t := sorted false t
    D := D.mapIdx fun i r => r.mapIdx fun s v => if (at1 t (i)) ≤ s then v + u else v
  return ⟨N, b, H, D⟩

/-- The plain live maximum: the weights are the row `i` of `H`, the scores are `0`. -/
def plain (N : ℕ) : Solver (Array ℤ) where
  ask w _ := ⟨let x := bestOf w; ((at1 w (x.toNat)), x, x), 1⟩
  shift w up u v := ⟨w.mapIdx fun s y => if u ≤ s ∧ (s : ℤ) ≤ v then (if up then y + 1 else y - 1) else y, 1⟩

def runsOf (r : Array ℤ) (lo hi : ℕ) : List Piece := ((List.range' lo (hi + 1 - lo)).map fun (s : ℕ) => ((s : ℤ), (s : ℤ), (at1 r (s))))

/-- `(case fits, wrong answers, steps, bound without the logarithm)` -/
def try1 (c : Case) : StateM ℕ (Option (ℕ × ℕ × ℕ)) := do
  let K := (Array.range c.b).map fun i => (Array.range c.N).map fun s => at2 c.H i s + at2 c.D i s
  let S := K.map bestOf
  if (List.range (c.b - 1)).any fun i => (at1 S (i + 1)) < (at1 S (i)) then return none
  let mut cuts : Array ℕ := #[0]
  for i in [0:c.b - 1] do cuts := cuts.push (← drawI (at1 S (i)) (at1 S (i + 1))).toNat
  cuts := cuts.push (c.N - 1)
  let mut rs : List Req := []
  let mut size := 1 + c.b
  for i in [0:c.b] do
    let lo := (← drawI (cuts.getD i 0) (at1 S (i))).toNat
    let hi := (← drawI (at1 S (i)) (cuts.getD (i + 1) 0)).toNat
    size := size + (hi + 1 - lo)
    rs := rs ++ [⟨i, 0, lo, hi, runsOf (c.D.getD i #[]) lo hi⟩]
  let E : Old (Array ℤ) := ⟨fun _ => plain c.N, fun i => ⟨c.H.getD i.toNat #[], 1⟩, fun i s => ⟨at2 c.H i.toNat s.toNat, 1⟩, fun _ _ => ⟨0, 1⟩⟩
  let r := oldRows E 0 (c.N - 1) 0 0 14 rs
  let good := (List.range c.b).map fun i => ((at1 S (i)), at2 K i (at1 S i).toNat)
  return some (if r.val = good then 0 else 1, r.cost, size)

/-- Case 2 at the root's halves, by brute force: how often `q_b < s_a` or `s_b < q_a` for neighbours. -/
def sides (c : Case) : ℕ × ℕ :=
  let S := (Array.range c.b).map fun i => bestOf ((Array.range c.N).map fun s => at2 c.H i s + at2 c.D i s)
  let q := c.H.map bestOf
  let m := (1 + c.b) / 2 - 1
  let e := (m + c.b) / 2
  if e < c.b ∧ m + 1 < e then (if (at1 q (e)) < (at1 S (m)) then 1 else 0, if (at1 S (e)) < (at1 q (m)) then 1 else 0) else (0, 0)

def many (g n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := Id.run do
  let mut st := g
  let mut (cs, wrong, f, b, steps, size) := (0, 0, 0, 0, 0, 0)
  for _ in [0:n] do
    let (c, g1) := gen st
    let (r, g2) := try1 c g1
    st := g2
    if let some (w, k, z) := r then
      let (x, y) := sides c
      cs := cs + 1; wrong := wrong + w; f := f + x; b := b + y; steps := steps + k; size := size + z
  return (cs, wrong, f, b, steps, size)

-- (cases, wrong, case 2 forward, case 2 backward, steps, size)
#eval many 1 3000
#eval many 77 3000

end RangeLIS.Short.OldRow.Test
