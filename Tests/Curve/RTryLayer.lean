import RangeLIS.Curve.RBirthDefs
import Tests.Curve.RTryJoint

/-!
 Runs of the programs of R5 (birth of a layer from points, leg adoptions, new inputs) against direct scans (not a proof).  Planted errors: (1) the change of `W_i` is not given to the live maximum; (2) the restricted solver is not repaired at an adoption; (3) the old `W_i` is searched with the new first leg; (4) an artificial offer costs a constant instead of a slope; (5) the new weights are not given to the live maximum.

**Paper:** `lem:layer-solvers`.
-/
set_option autoImplicit false
namespace RangeLIS.Curve.Try
open Steps WaveLIS
open RangeLIS.BelowHalf.Store (Cold Vec Table)
open RangeLIS.BelowHalf (Dual.Roots Dual.ask)

/-- a random partial permutation on slots `1 … w`, heights `1 … h`, by slots -/
def points (seed w h : Nat) : List Point × Nat := Id.run do
  let mut s := seed; let mut L : List Point := []
  for i in [1:w+1] do
    s := rnj s; let y : Int := 1 + (s/65536) % h; s := rnj s
    if (s/65536) % 4 ≠ 0 ∧ L.all (fun z => z.2 ≠ y) then L := L ++ [((i : Int), y)]
  return (L, s)

/-- one event: a slot loses its point, or an empty slot gets one at a free height -/
def event (s w h : Nat) (Z : List Point) : List Point :=
  let i : Int := 1 + (s/65536) % w; let y : Int := 1 + (s/1048576) % h
  if Z.any (fun z => z.1 = i) then Z.filter fun z => z.1 ≠ i
  else if Z.any (fun z => z.2 = y) then Z else (Z.filter fun z => z.1 < i) ++ [(i, y)] ++ Z.filter fun z => i < z.1

/-- marks by strictly increasing heights and decreasing slots -/
def marks (seed w h : Nat) : List Point × Nat := Id.run do
  let mut s := seed; let mut L : List Point := []; let mut x := w; let mut y := 0
  for _ in [0:4] do
    s := rnj s; y := y + (if L.isEmpty then 0 else 1) + (s/65536) % 3; s := rnj s; x := x - (s/65536) % 3
    if y ≤ h then L := L ++ [((x : Int), (y : Int))]
  return (L, s)

/-- weights that do not decrease along the sites, with increasing differences -/
def weights (seed N X : Nat) : Int → Int → Int := fun i x => Id.run do
  let mut v : Int := 0
  for k in [0:i.toNat+1] do for y in [1:x.toNat+1] do
    if (rnj (rnj (seed + 31 * k + 1009 * y)) / 65536) % 4 = 0 then v := v + 1
  return if i < N ∧ x < X then v else 0

/-- the values of a function on `0 … n-1 × 0 … m-1`, once -/
def table (g : Int → Int → Int) (n m : Nat) : Array (Array Int) := (Array.range n).map fun (i : Nat) => (Array.range m).map fun (j : Nat) => g (i : Int) (j : Int)

def refitE (e : Nat) (K : Birth) (s : LayerSolver) (f a a' c : Entry) (VA VC : List Shift) : Steps LayerSolver := do
  let RA ← mapL (fun v : Shift => ((⟨v.2.1, v.2.2.1, v.1, v.1⟩, v.2.2.2) : Rect)) VA
  let IA ← rectsT K.X.x₀ K.X.x₁ K.X.p₀ K.X.p₁ RA
  let RC ← mapL (fun v : Shift => ((⟨v.1, v.1, v.2.1, v.2.2.1⟩, v.2.2.2) : Rect)) VC
  let IC ← rectsT K.X.p₀ K.X.p₁ K.z₀ K.z₁ RC
  let L ← namesT K s f (if e = 3 then a' else a) c (if e = 1 then zeroScreen else sumScreen [IA.testT]) (sumScreen [IC.testT]) (K.X.i₁ + 1 - K.X.i₀).toNat K.X.i₀ s.L
  let J ← if e = 2 then pure s.J else jointSetT K.pick K.X f a' s.J [] VA
  return ⟨J, L⟩

/-- (wrong, questions, adoptions, new input families, shifts of the legs) -/
def layer (e seed N w h : Nat) : Nat × Nat × Nat × Nat × Nat := Id.run do
  let (Z₀, s₁) := points seed w h
  let (mks, s₂) := marks s₁ w h
  let r := mks.length
  if r = 0 then return (0, 0, 0, 0, 0)
  let m : Int → Point := fun p => mks.getD p.toNat (0, 0)
  let X : Slab := ⟨0, N - 1, 0, h, 0, r - 1, 5⟩
  let L : Int := 1000
  let ext : Int → Int := fun d => if e = 4 then -3 else -L * d
  let A := fun (Z : List Point) (x p : Int) => if x ≤ (m p).2 then score Z (0, x) (m p) else ext (x - (m p).2)
  let C := fun (Z : List Point) (p j : Int) => if (m p).2 ≤ j then score Z (m p) ((w : Int), j) else ext ((m p).2 - j)
  let tA := fun (Z : List Point) => table (A Z) (h + 1) r
  let tC := fun (Z : List Point) => table (C Z) r (h + 1)
  let mut f := table (weights s₂ N (h + 1)) N (h + 1)
  let rd := fun (g : Array (Array Int)) => (fun i x => return ent g i x : Entry)
  let K := (legBirthT X 0 h (rd f) (rd (tA Z₀)) (rd (tC Z₀)) (fun p => return (m p).2) L Z₀).val
  let mut s := (birthT K).val
  let mut a := tA Z₀; let mut c := tC Z₀
  let mut Z := Z₀; let mut z := s₂
  let mut bad := 0; let mut q := 0; let mut ad := 0; let mut re := 0; let mut sh := 0
  for k in [0:5] do
    for i in [0:N] do
      let W : Int → Int := fun p => (scan3 (fun x => ent f i x + ent a x p) 0 h).1
      match (s.L.get i).val with
      | none => bad := bad + 1
      | some R => for j in [0:h+1] do
        q := q + 1
        if (Dual.ask (K.base i) (rd c) R j).val ≠ scan3 (fun p => W p + ent c p j) 0 (r - 1) then bad := bad + 1
      for p in [0:r] do for u in [0:h+1] do
        q := q + 1
        if (jointAskT K.pick X (rd f) (rd a) s.J i p u h).val ≠ scan3 (fun x => ent f i x + ent a x p) u h then bad := bad + 1
    if k % 2 = 0 then
      let mut Z' := Z
      for _ in [0:1 + k] do z := rnj z; Z' := event z w h Z'
      let a' := tA Z'; let c' := tC Z'
      let VA := shifts (fun p x => ent a x p) (fun p x => ent a' x p) r (h + 1)
      let VC := shifts (ent c) (ent c') r (h + 1)
      s := if e = 0 then (refitT K s (rd f) (rd a) (rd a') (rd c) VA VC).val.1 else (refitE e K s (rd f) (rd a) (rd a') (rd c) VA VC).val
      Z := Z'; a := a'; c := c'; ad := ad + 1; sh := sh + VA.length + VC.length
    else
      z := rnj z
      let f' := table (weights z N (h + 1)) N (h + 1)
      let U := (List.range N).filterMap fun i =>
        let us := (shifts (ent f) (ent f') N (h + 1)).filter fun v => v.1 = i
        if us.isEmpty then none else some ((i : Int), us.flatMap fun v => List.replicate v.2.2.2.natAbs (decide (0 < v.2.2.2), v.2.1, v.2.2.1))
      let t := (reweighT K s (rd f) (rd f') (rd a) (rd c) U).val
      s := if e = 5 then ⟨t.J, s.L⟩ else t
      f := f'; re := re + 1
  return (bad, q, ad, re, sh)

/-- `ERR` is the number of the planted error; 0 is the program itself. -/
def main : IO Unit := do
  let e := ((← IO.getEnv "ERR").bind String.toNat?).getD 0
  let out ← IO.getStdout
  for s in [1:25] do
    let r := layer e (s*7919+3) (1 + s % 3) (1 + s/2 % 5) (1 + s/3 % 4)
    out.putStrLn s!"error {e} seed {s}: {r}"
    out.flush

end RangeLIS.Curve.Try

/-- Run it with `lake env lean --run`. -/
def main : IO Unit := RangeLIS.Curve.Try.main
