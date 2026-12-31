import RangeLIS.Short.ShortUniformThe

/-! Test of the programs for the numbers: compared with a direct search, and the whole program is run on small arrays. -/

open RangeLIS.Short RangeLIS

def slowRoot (n r S : ℕ) : ℕ := ((List.range (n + 1)).find? fun x => n ≤ S * x ^ r).getD 0

def testNums : ℕ × ℕ × ℕ := Id.run do
  let mut bad := 0; let mut all := 0; let mut most := 0
  for n in List.range 400 do
    if n ≥ 1 then
      for r in [1, 2, 3, 5, 16] do
        for S in [1, 2, 3, 7, 20] do
          all := all + 1
          let x := rootT n r S (lgT n).val
          if x.val ≠ slowRoot n r S then bad := bad + 1
          if x.cost > (r + 2) * (lgT n).val + 1 then bad := bad + 1
          let R := (n + S * S - 1) / (S * S)
          if ¬ (n ≤ R * S * S ∧ (R - 1) * S * S < n) then bad := bad + 1
          most := max most x.cost
  return (bad, all, most)

#eval testNums

/-- `p/s = 2/5` and `3/5`: `(kind, S, g, E)` and the steps for the numbers. -/
def show' (N : UConsts) (n : ℕ) : String × ℕ × ℕ × ℕ × ℕ :=
  let c := curveT N n
  (match c.val.kind with | .scratch => "scratch" | .low => "low" | .high => "high", c.val.S, c.val.g, c.val.cap.E, c.cost)

#eval [10, 100, 10^4, 10^6, 10^12].map (show' ⟨16, 1, 1, 2, 50, 1, 1, 1, 2, 5⟩)
#eval [10, 100, 10^4, 10^6, 10^12].map (show' ⟨16, 1, 1, 2, 50, 1, 1, 1, 3, 5⟩)

/-- The program of thm:main is run for `n = 12`: `(structure, steps of preprocessing, (answer, right answer) for three queries)`.
What this shows: the definitions compute.  What it does not show: right answers.  With limits as small as these the group is given up, and the answers are 0 as sec:limits says; with limits like those of the theorem the interpreter runs out of stack.  The structure of thm:below is **not run here**: it did not end in 40 seconds, because at this size its parts do not shrink. -/
def lisOf (L : List ℤ) : ℕ := ((L.foldl (fun T x => (T.takeWhile (· < x)) ++ x :: (T.dropWhile (· < x)).drop 1) []) : List ℤ).length

def runIt (N : UConsts) (n : ℕ) : String × ℕ × List (ℕ × ℕ) :=
  let S := theCurve N
  let L := (List.range n).map fun i => ((i * 7 % (n + 1) : ℕ) : ℤ)
  let c := (curveT N n).val
  let w := (List.range (uBits N n c.S)).map fun i => decide (i * i % 7 < 3)
  let r := S.start w L
  let σ := (S.assign r.val 0 3).val
  let L' := L.set 0 3
  (match c.kind with | .scratch => "scratch" | .low => "low" | .high => "high", r.cost,
    [(0, n - 1), (1, n / 2), (n / 3, n - 2)].map fun q => ((S.ask σ q.1 q.2).val, lisOf ((L'.drop q.1).take (q.2 + 1 - q.1))))

#eval runIt ⟨16, 1, 1, 2, 50, 1, 1, 1, 2, 5⟩ 12
#eval runIt ⟨16, 0, 40, 1, 0, 40, 1, 1, 3, 4⟩ 12
