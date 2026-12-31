import RangeLIS.Curve.RRunDefs

/-!
# R4, replacing one maximum by another: the program (definitions only)

**Paper:** `lem:renew`.

Source: R4 "Replacing the persistent optimizer".  Statement: `RStatements.lean`.

**The state** is that of paper 2, live maximum (`BelowHalf/LiveDefs.lean`): `Dual.Roots`, the stores of the weights `b`, the maxima `G`, a nondecreasing witness `u` and the slack `e = h - b` with range minima, over the initial functions `B : Dual.Base`.

`swapT`, in the order of the text:
1. the known change of the weights becomes a stripe store (`Stripe`); with it the screen of `M' - M` becomes one of `D = b' - b + M' - M` (`Screen.plusRows`);
2. "Apply R3 to obtain `G' - G`" (`runsT`);
3. "A second old live maximum uses matrix `Mᵀ`, weights `-G`, maxima `-h`, slack identically zero, and witness at `j` equal to the old least ordinary winner at `j`" (`turned`); all its initial functions are read from the old version;
4. on it, with the change `-(G' - G)` of its weights, R3 gives the runs of `-(h' - h)`;
5. "use range additions to install `b', G', e' = e + (h' - h) - (b' - b)`";
6. `renewT`: the new witnesses.  A task is an interval `a … b` of rows.  It is done if both ends have the same new witness (then all rows have), or if the screen certifies the constant `0` for `(f_p - f'_p)(j) + h'(p) - h(p)` on the box between the two old witnesses (then every old witness
   still attains); one row is done directly.

**Difference against the text.**  The text first finds the rows whose witness changes, then bisects these; here one bisection does both.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Store (Cold Vec)
open RangeLIS.BelowHalf.Dual (Base Roots Event ask edit start)

/-! ### Stripes -/

/-- The initial function zero. -/
def zeroCold : Cold := ⟨fun _ => return 0, fun _ _ => return 0⟩

/-- A function on `lo … hi`, and its negative; both stores know their minima, so that constancy can be tested. -/
structure Stripe where
  lo : ℤ
  hi : ℤ
  p : Vec
  m : Vec

namespace Stripe

def zeroT (lo hi : ℤ) : Steps Stripe := do
  let p ← Vec.start lo hi
  let m ← Vec.start lo hi
  return ⟨lo, hi, p, m⟩

def addT (W : Stripe) (l h c : ℤ) : Steps Stripe := do
  let p ← W.p.add zeroCold l h c
  let m ← W.m.add zeroCold l h (-c)
  return ⟨W.lo, W.hi, p, m⟩

/-- Add `c` times the value of every piece on the piece. -/
def addAllT (c : ℤ) : Stripe → List Piece → Steps Stripe
  | W, [] => do tick; return W
  | W, r :: L => do
    tick
    let W' ← W.addT r.1 r.2.1 (c * r.2.2)
    addAllT c W' L

def getT (W : Stripe) (i : ℤ) : Steps ℤ := W.p.get zeroCold i

/-- Has the function one value on `l … h`?  Its least value and that of its negative tell. -/
def flatT (W : Stripe) (l h : ℤ) : Steps Bool := do
  let x ← W.p.least zeroCold l h
  let y ← W.m.least zeroCold l h
  return decide (x + y = 0)

end Stripe

/-! ### Screens with stripes, and transposed screens -/

def addValsT (W : Stripe) : List (ℤ × ℤ) → List ℤ → Steps (List ℤ)
  | x :: L, v :: V => do
    tick
    let w ← W.getT x.1
    let r ← addValsT W L V
    return (v + w) :: r
  | _, _ => do tick; return []

def addFlagsT (W : Stripe) : List Box → List (Option ℤ) → Steps (List (Option ℤ))
  | b :: L, t :: T => do
    tick
    let f ← W.flatT b.r₁ b.r₂
    let w ← W.getT b.r₁
    let r ← addFlagsT W L T
    return (if f then t.map (· + w) else none) :: r
  | _, _ => do tick; return []

/-- The screen of `D p j + w p`, from the screen of `D` and the store of `w`. -/
def Screen.plusRows (Q : Screen) (W : Stripe) : Screen where
  points L := do
    let V ← Q.points L
    addValsT W L V
  test L := do
    let T ← Q.test L
    addFlagsT W L T

/-- The screen of the transposed difference: "transposition preserves the screens". -/
def Screen.turn (Q : Screen) : Screen where
  points L := do
    let L' ← mapL (fun x : ℤ × ℤ => (x.2, x.1)) L
    Q.points L'
  test L := do
    let L' ← mapL Box.flip L
    Q.test L'

/-! ### Live maxima as solvers -/

/-- The live maximum of paper 2, whose matrix is read by `m`, as an old optimizer. -/
def live (B : Base) (m : ℤ → ℤ → Steps ℤ) : Solver Roots where
  ask R j := ask B m R j
  shift R up v w := do
    let r ← edit B m m R (Event.weight B up v w)
    return r.1

/-- **The temporary transpose**: weights `-G`, maxima `-h = -(b + e)`, slack zero, witness the old least winner; every initial value is read from the version `R`. -/
def turned (B : Base) (m : ℤ → ℤ → Steps ℤ) (R : Roots) : Base where
  lo := B.x0
  hi := B.x1
  x0 := B.lo
  x1 := B.hi
  adm _ := return B.lo
  b := Cold.points fun j => do
    let g ← R.G.get B.G j
    return -g
  G := Cold.points fun p => do
    let x ← R.b.get B.b p
    let e ← R.z.get B.z p
    return -(x + e)
  u := Cold.points fun j => do
    let r ← ask B m R j
    return r.2.1
  z := zeroCold

/-! ### The witnesses -/

/-- Both ends of every interval, in order. -/
def endsT : List (ℤ × ℤ) → Steps (List ℤ)
  | [] => do tick; return []
  | I :: L => do
    tick
    let r ← endsT L
    return I.1 :: I.2 :: r

/-- An interval `a … b` of rows with its old and its new witnesses at both ends. -/
structure Wits where
  a : ℤ
  b : ℤ
  o₁ : ℤ
  o₂ : ℤ
  n₁ : ℤ
  n₂ : ℤ

/-- "The projection of `u(p)` onto the interval of minima", whose ends are `x` and `y`. -/
def clampI (u x y : ℤ) : ℤ := max x (min u y)

/-- `U`: old witnesses; `V`, `W`: the least and the greatest minimum (second components). -/
def witsT : List (ℤ × ℤ) → List ℤ → List (ℤ × ℤ) → List (ℤ × ℤ) → Steps (List Wits)
  | I :: L, u :: u' :: U, v :: v' :: V, w :: w' :: W => do
    tick
    let r ← witsT L U V W
    return ⟨I.1, I.2, u, u', clampI u v.2 w.2, clampI u' v'.2 w'.2⟩ :: r
  | _, _, _, _ => do tick; return []

/-- The answer of a task is the list of the pieces that have to be overwritten. -/
def witTurnT : List Wits → List (Option ℤ) → Steps (List (Turn (ℤ × ℤ) (List Piece) Unit))
  | h :: L, t :: T => do
    tick
    let R ← witTurnT L T
    if t = some 0 then return .done [] :: R
    else if h.n₁ = h.n₂ then return .done [(h.a, h.b, h.n₁)] :: R
    else return .split (h.a, (h.a + h.b) / 2) ((h.a + h.b) / 2 + 1, h.b) () :: R
  | _, _ => do tick; return []

/-- **The rows whose witness changes, with their new witnesses, as pieces.**  `O`, `t`: the old transposed maximum; `Q`: the screen of the change of its weighted entries; `Q'`: the same with the change of `h` added; `u`: reads the old witness. -/
def renewT {σ : Type} (O : Solver σ) (Q Q' : Screen) (X : Axes) (t : σ) (u : ℤ → Steps ℤ) : Steps (List Piece) := do
  let A ← batchT (fun L => do
      let E ← endsT L
      let U ← traverseL u E
      let V ← pointsT O Q X t false E
      let W ← pointsT O Q X t true E
      let H ← witsT L U V W
      let B ← mapL (fun h : Wits => (⟨h.o₁, h.o₂, h.a, h.b⟩ : Box)) H
      let T ← Q'.test B
      witTurnT H T) (fun _ => appendL) (X.d + 1) [(X.c₀, X.c₁)]
  return A.headD []

/-! ### The replacement -/

/-- Add `c` times the value of every piece on the piece. -/
def addRunsT (C : Cold) (c : ℤ) : Vec → List Piece → Steps Vec
  | v, [] => do tick; return v
  | v, r :: L => do
    tick
    let v' ← v.add C r.1 r.2.1 (c * r.2.2)
    addRunsT C c v' L

/-- **One maximum replaced by another in one step.**  `m`, `m'` read the old and the new matrix; `Q` is the screen of `M' - M`; `R` is the old version; `ws` are the signed unit intervals of the change of the weights.  Returned: the new version, and all runs of `G' - G`. -/
def swapT (B : Base) (m : ℤ → ℤ → Steps ℤ) (Q : Screen) (R : Roots) (ws : List (Bool × ℤ × ℤ)) : Steps (Roots × List Piece) := do
  let q ← DynLIS.CubeBlock.K3.wide (max (B.hi - B.lo) (B.x1 - B.x0)).toNat
  let w ← mapL (fun x : Bool × ℤ × ℤ => ((x.2.1, x.2.2, BelowHalf.Dual.sign x.1) : Piece)) ws
  -- the change of the maximum
  let W₀ ← Stripe.zeroT B.lo B.hi
  let W ← W₀.addAllT 1 w
  let J ← runsT (live B m) (Q.plusRows W) ⟨B.lo, B.hi, B.x0, B.x1, q.1⟩ R
  -- the change of the least weights `h`, by the temporary transpose
  let V₀ ← Stripe.zeroT B.x0 B.x1
  let V ← V₀.addAllT (-1) J
  let B' := turned B m R
  let O := live B' fun j p => m p j
  let X : Axes := ⟨B.x0, B.x1, B.lo, B.hi, q.1⟩
  let Q' := Q.turn.plusRows V
  let t ← start B'
  let I ← runsT O Q' X t
  -- the new witnesses
  let H₀ ← Stripe.zeroT B.lo B.hi
  let H ← H₀.addAllT (-1) I
  let U ← renewT O Q' (Q'.turn.plusRows H).turn X t (R.u.get B.u)
  -- the new version
  let b ← addRunsT B.b 1 R.b w
  let G ← addRunsT B.G 1 R.G J
  let z₁ ← addRunsT B.z (-1) R.z I
  let z ← addRunsT B.z (-1) z₁ w
  let u ← BelowHalf.Store.setAll B.u R.u U
  return (⟨b, G, u, z⟩, J)

end RangeLIS.Curve
