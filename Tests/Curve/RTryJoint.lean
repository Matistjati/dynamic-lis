import RangeLIS.Curve.RJointDefs

/-!
 Runs of the programs of R2 (the restricted solver of many names, and one name with private shifts) against direct scans (not a proof).  Planted errors: (1) the marked pivots are not repaired; (2) the marked names are not overwritten; (3) both ties use the store of the least winner.

**Paper:** `lem:joint`.
-/
set_option autoImplicit false
namespace RangeLIS.Curve.Try
open Steps
open RangeLIS.BelowHalf.Store (Cold Vec)

def rnj (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

/-- increasing differences: row and column parts, and the sum of a nonnegative density -/
def monge (seed R C : Nat) : Array (Array Int) := Id.run do
  let mut s := seed
  let mut d : Array (Array Int) := Array.replicate R (Array.replicate C 0)
  let mut row : Array Int := #[]; let mut col : Array Int := #[]
  for _ in [0:R] do s := rnj s; row := row.push (((s/65536) % 4 : Nat) - 1)
  for _ in [0:C] do s := rnj s; col := col.push (((s/65536) % 4 : Nat) - 2)
  let mut D := d
  for i in [0:R] do for j in [0:C] do
    s := rnj s
    let e : Int := if (s/65536) % 4 = 0 then 1 else 0
    let u := if i = 0 then 0 else (D[i-1]!)[j]!
    let l := if j = 0 then 0 else (D[i]!)[j-1]!
    let c := if i = 0 ∨ j = 0 then 0 else (D[i-1]!)[j-1]!
    D := D.modify i fun r => r.set! j (e + u + l - c)
  for i in [0:R] do for j in [0:C] do d := d.modify i fun r => r.set! j ((D[i]!)[j]! + row[i]! + col[j]!)
  return d

def ent (m : Array (Array Int)) (i j : Int) : Int := (m[i.toNat]!)[j.toNat]!

/-- maximum, least and greatest winner -/
def scan3 (g : Int → Int) (s t : Int) : Int × Int × Int := Id.run do
  let mut b := (g s, s, s)
  for k in [1:(t + 1 - s).toNat] do
    let x := s + k; let v := g x
    if v > b.1 then b := (v, x, x) else if v = b.1 then b := (b.1, b.2.1, x)
  return b

/-- all changes of the lines of `m` to `m'`, by runs; `line i` along `x` -/
def shifts (g g' : Int → Int → Int) (n m : Nat) : List Shift := Id.run do
  let mut L : List Shift := []
  for i in [0:n] do for x in [0:m] do
    let d := g' i x - g i x
    let e := if x = 0 then 0 else g' i (x - 1 : Nat) - g i (x - 1 : Nat)
    if d ≠ e then L := L ++ [((i : Int), (x : Int), (m : Int) - 1, d - e)]
  return L

def flipLo : Sw → Sw
  | .nil => .nil
  | .node lo _ l r => .node lo lo (flipLo l) (flipLo r)

/-- (wrong, questions, repairs, tied questions, shifts) -/
def one (e seed N X R : Nat) : Nat × Nat × Nat × Nat × Nat := Id.run do
  let S : Slab := ⟨0, N - 1, 0, X - 1, 0, R - 1, 5⟩
  let f₀ := monge seed N X; let a₀ := monge (seed + 11) X R
  let C : Pick := fun i p s t => return (scan3 (fun x => ent f₀ i x + ent a₀ x p) s t).2
  let mut J : Sw := .nil; let mut f := f₀; let mut a := a₀
  let mut bad := 0; let mut q := 0; let mut rep := 0; let mut tied := 0; let mut sh := 0
  for k in [0:5] do
    for i in [0:N] do for p in [0:R] do for s in [0:X] do for t in [s:X] do
      let want := scan3 (fun x => ent f i x + ent a x p) s t
      q := q + 1
      if want.2.1 ≠ want.2.2 then tied := tied + 1
      if (jointAskT C S (fun i x => return ent f i x) (fun x p => return ent a x p) (if e = 3 then flipLo J else J) i p s t).val ≠ want then bad := bad + 1
    let f' := if k % 3 = 1 then f else monge (seed + 100 * k + 7) N X
    let a' := if k % 3 = 2 then a else monge (seed + 100 * k + 9) X R
    let U := shifts (ent f) (ent f') N X
    let V := shifts (fun p x => ent a x p) (fun p x => ent a' x p) R X
    J := (jointSetT C S (fun i x => return ent f' i x) (fun x p => return ent a' x p) J (if e = 2 then [] else U) (if e = 1 then [] else V)).val
    f := f'; a := a'; rep := rep + 1; sh := sh + U.length + V.length
  -- one name with private shifts, on a part of the axes, from the last version
  let i : Int := seed % N; let lo : Int := (seed / 7) % X; let ql : Int := (seed / 3) % R
  let O := lineSolver C S (fun i x => return ent f i x) (fun x p => return ent a x p) J i lo (X - 1) ql (R - 1)
  let mut W := (lineStart lo (X - 1)).val
  let mut w : Int → Int := fun x => ent f i x
  let mut z := seed
  for _ in [0:4] do
    for p in [ql.toNat:R] do
      q := q + 1
      if (O.ask W p).val ≠ scan3 (fun x => w x + ent a x p) lo (X - 1) then bad := bad + 1
    z := rnj z; let v : Int := (z/65536) % X; z := rnj z; let v' : Int := (z/65536) % X; z := rnj z
    let up := (z/65536) % 2 = 0
    W := (O.shift W up v v').val
    let old := w
    w := fun x => if v ≤ x ∧ x ≤ v' then old x + (if up then 1 else -1) else old x
  return (bad, q, rep, tied, sh)

def runs (e : Nat) : Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut t := (0,0,0,0,0)
  for s in [1:61] do
    let (a,b,c,d,f) := one e (s*7919+3) (1 + s % 4) (1 + s/3 % 7) (1 + s/2 % 5)
    t := (t.1 + a, t.2.1 + b, t.2.2.1 + c, t.2.2.2.1 + d, t.2.2.2.2 + f)
  return t

#eval (List.range 4).map runs
end RangeLIS.Curve.Try
