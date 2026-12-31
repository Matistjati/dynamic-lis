import RangeLIS.Curve.RSwapDefs

/-!
 Runs of the programs on small random cases (not a proof; a check against slips before the proofs).

**Paper:** `lem:signed`, `lem:history`, `lem:new-maxima`.
-/
set_option autoImplicit false
namespace RangeLIS.Curve.Try
open Steps RangeLIS.BelowHalf.Dual RangeLIS.BelowHalf.Store

def rnd (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648
/-- increasing differences: sum of a nonnegative density -/
def mat (seed R C k : Nat) : Array (Array Int) := Id.run do
  let mut s := seed
  let mut d : Array (Array Int) := Array.replicate R (Array.replicate C 0)
  for _ in [0:k] do
    s := rnd s; let p := (s / 65536) % R; s := rnd s; let j := (s/65536) % C
    -- add one on rows ≥ p, columns ≥ j
    for a in [p:R] do for b in [j:C] do d := d.modify a (·.modify b (·+1))
  return d
def getM (M : Array (Array Int)) (p j : Int) : Int := (M.getD p.toNat #[]).getD j.toNat 0
def maxs (R C : Nat) (b : Int → Int) (M : Int → Int → Int) : Array (Int × Int × Int) := Id.run do
  let mut A := #[]
  for j in [0:C] do
    let mut v := b 0 + M 0 j; let mut l : Int := 0; let mut g : Int := 0
    for p in [1:R] do
      let w := b p + M p j
      if w > v then v := w; l := p; g := p
      else if w = v then g := p
    A := A.push (v,l,g)
  return A
def dense (D : Int → Int → Int) (noise : Bool) : Screen where
  points L := return L.map fun x => D x.1 x.2
  test L := return L.map fun b => Id.run do
    let c := D b.r₁ b.c₁
    let mut ok := true
    for p in [b.r₁.toNat : b.r₂.toNat+1] do for j in [b.c₁.toNat : b.c₂.toNat+1] do if D p j ≠ c then ok := false
    if noise ∧ (b.r₁ + b.c₁) % 3 = 1 then ok := false
    return if ok then some c else none
def coldOf (f : Int → Int) : Cold := ⟨fun i => return f i, fun l h => return Id.run do
  let mut m := f l
  for i in [l.toNat:h.toNat+1] do m := min m (f i)
  return m⟩
def mkBase (R C : Nat) (b : Int → Int) (M : Int → Int → Int) : Base := Id.run do
  let A := maxs R C b M
  let G := fun j : Int => (A.getD j.toNat (0,0,0)).1
  let mut u : Array Int := #[]; let mut z : Array Int := #[]
  for p in [0:R] do
    let mut v := G 0 - M p 0; let mut w : Int := 0
    for j in [1:C] do if G j - M p j < v then v := G j - M p j; w := j
    u := u.push w; z := z.push (v - b p)
  return ⟨0, R-1, 0, C-1, fun _ => return 0, coldOf b, coldOf G, coldOf (fun p => u.getD p.toNat 0), coldOf (fun p => z.getD p.toNat 0)⟩

/-- one round: old state from dense, swap to a new one, then compare all reads of the new state, and once more a second swap -/
def round (seed R C k : Nat) (noise : Bool) : Nat × Nat × Nat := Id.run do
  let M := mat seed R C k; let M' := mat (seed*7+1) R C k; let M'' := mat (seed*7+2) R C k
  let rows : Array Int := Id.run do
    let mut s := seed; let mut a := #[]
    for _ in [0:R] do s := rnd s; a := a.push (((s/65536) % 5 : Nat) : Int)
    return a
  let b := fun p : Int => rows.getD p.toNat 0
  let B := mkBase R C b (getM M)
  let R0 := (start B).val
  let ws := [(true, (seed % R : Int), (seed % R + 2 : Int)), (false, (0:Int), (seed/3 % R : Int))]
  let tot := fun p : Int => (ws.map fun w => if w.2.1 ≤ p ∧ p ≤ w.2.2 then sign w.1 else 0).sum
  let r := swapT B (fun p j => return getM M p j) (dense (fun p j => getM M' p j - getM M p j) noise) R0 ws
  let b' := fun p => b p + tot p
  let r2 := swapT B (fun p j => return getM M' p j) (dense (fun p j => getM M'' p j - getM M' p j) noise) r.val.1 ws
  let b2 := fun p => b' p + tot p
  let mut bad := 0; let mut cnt := 0
  for (V, N, w, w0, N0, J) in [(r.val.1, M', b', b, M, r.val.2), (r2.val.1, M'', b2, b', M', r2.val.2)] do
    let A := maxs R C w (getM N); let A0 := maxs R C w0 (getM N0)
    for j in [0:C] do
      let a := (ask B (fun p j => return getM N p j) V j).val
      cnt := cnt + 1
      if a ≠ A.getD j (0,0,0) then bad := bad + 1
      let v := (J.filter fun p => p.1 ≤ (j:Int) ∧ (j:Int) ≤ p.2.1).map (·.2.2)
      if v ≠ [(A.getD j (0,0,0)).1 - (A0.getD j (0,0,0)).1] then bad := bad + 1
  return (bad, cnt, r.val.2.length)

#eval Id.run do
  let mut bad := 0; let mut cnt := 0; let mut runs := 0
  for s in [1:150] do
    let (a,b,c) := round (s*97+5) (1 + s % 7) (1 + s/7 % 6) (s % 9) (s % 2 = 0)
    bad := bad + a; cnt := cnt + b; runs := runs + c
  return (bad, cnt, runs)
end RangeLIS.Curve.Try
