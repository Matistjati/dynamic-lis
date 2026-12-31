import Tests.Curve.RTry

/-!
 Runs of the list programs on random lists of ordered boxes with one screen (not a proof).

**Paper:** `lem:signed`, `lem:history`, `lem:new-maxima`.
-/
set_option autoImplicit false
namespace RangeLIS.Curve.Try
open Steps RangeLIS.BelowHalf.Dual RangeLIS.BelowHalf.Store

/-- a random increasing walk of box corners: the boxes touch, leave gaps, or are single rows/columns -/
def boxes (seed R C : Nat) : List (Nat × Nat × Nat × Nat) := Id.run do
  let mut s := seed; let mut p := 0; let mut j := 0; let mut L := []
  for _ in [0:6] do
    s := rnd s; let h := (s/65536) % 3; s := rnd s; let w := (s/65536) % 3
    if p + h < R ∧ j + w < C then L := L ++ [(p, p+h, j, j+w)]
    s := rnd s; p := p + h + (s/65536) % 2; s := rnd s; j := j + w + (s/65536) % 2
  return L

/-- optimizer of one box: a dense table of weights as version -/
def denseSolver (M : Int → Int → Int) (r₀ r₁ : Nat) : Solver (List Int) where
  ask s j := return Id.run do
    let val := fun p : Nat => s.getD (p - r₀) 0 + M p j
    let mut v := val r₀; let mut l := r₀; let mut g := r₀
    for p in [r₀+1:r₁+1] do
      if val p > v then v := val p; l := p; g := p
      else if val p = v then g := p
    return (v, (l:Int), (g:Int))
  shift s up v w := return s.mapIdx fun i x => if v ≤ ((i + r₀ : Nat) : Int) ∧ ((i + r₀ : Nat) : Int) ≤ w then x + sign up else x

def many (seed R C k : Nat) (noise : Bool) : Nat × Nat × Nat × Nat := Id.run do
  let M := mat seed R C k; let M' := mat (seed*7+1) R C k
  let bs := boxes (seed*13+5) R C
  let D := fun p j => getM M' p j - getM M p j
  let mut s := seed*31+7; let mut jobs : List (Job (List Int) × List Int) := []; let mut i := 0; let mut ws : List (List Int) := []
  for (a,b,c,d) in bs do
    let mut w : List Int := []
    for _ in [a:b+1] do s := rnd s; w := w ++ [(((s/65536) % 4 : Nat) : Int)]
    s := rnd s
    let xs : List Int := (List.range (d+1-c)).flatMap fun t => if (s/65536 + t) % 3 = 0 then [] else if (s/65536+t) % 3 = 1 then [((c+t : Nat):Int)] else [((c+t:Nat):Int), ((c+t:Nat):Int)]
    jobs := jobs ++ [(⟨i, denseSolver (getM M) a b, w, a, b, c, d⟩, xs)]
    ws := ws ++ [w]; i := i + 1
  let mut bad := 0; let mut cnt := 0; let mut runs := 0
  let Rl := (manyPointsT (dense D noise) 4 false jobs).val
  let Rg := (manyPointsT (dense D noise) 4 true jobs).val
  let Rr := (manyRunsT (dense D noise) 4 (jobs.map (·.1))).val
  if Rl.length ≠ jobs.length ∨ Rg.length ≠ jobs.length ∨ Rr.length ≠ jobs.length then bad := bad + 1
  for ((J, xs), w, al, ag, rr) in jobs.zip (ws.zip (Rl.zip (Rg.zip Rr))) do
    let new := denseSolver (getM M') J.r₀.toNat J.r₁.toNat
    let old := denseSolver (getM M) J.r₀.toNat J.r₁.toNat
    let wantl := xs.map fun j => let a := (new.ask w j).val; (a.1, a.2.1)
    let wantg := xs.map fun j => let a := (new.ask w j).val; (a.1, a.2.2)
    cnt := cnt + xs.length; runs := runs + rr.length
    if al ≠ wantl ∨ ag ≠ wantg then bad := bad + 1
    -- the runs: coverage, values, maximality
    let vals := rr.flatMap fun p => (List.range (p.2.1 + 1 - p.1).toNat).map fun _ => p.2.2
    let want := (List.range (J.c₁ + 1 - J.c₀).toNat).map fun t => (new.ask w (J.c₀ + t)).val.1 - (old.ask w (J.c₀ + t)).val.1
    if vals ≠ want then bad := bad + 1
    if (rr.zip (rr.drop 1)).any fun p => p.1.2.2 = p.2.2.2 then bad := bad + 1
  return (bad, jobs.length, cnt, runs)

#eval Id.run do
  let mut t := (0,0,0,0)
  for s in [1:400] do
    let (a,b,c,d) := many (s*97+5) (3 + s % 7) (3 + s/7 % 6) (s % 11) (s % 2 = 0)
    t := (t.1 + a, t.2.1 + b, t.2.2.1 + c, t.2.2.2 + d)
  return t
end RangeLIS.Curve.Try
