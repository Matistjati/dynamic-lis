import RangeLIS.Machine.TacTypes

/-! # The translator: recursors, and how the constants are chosen -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace RangeLIS.Machine.Tr

/-- `P`, by cases on `s`; then it is true by computation. -/
def byCasesOn (P s : Expr) : MetaM Expr := do
  let pf ← mkFreshExprMVar (Expr.forallE `t (← inferType s) (← kabstract P s) .default)
  let (x, g) ← pf.mvarId!.intro1
  for c in ← g.cases x do c.mvarId.refl
  instantiateMVars (mkApp pf s)

/-- A recursor whose recursive values are not used, as a case distinction with a constant type. What follows the value that is distinguished goes
into the cases (`_sparseCasesOn` is of this kind); then the equality is proved by cases, otherwise it holds by definition. -/
def recToCases (e : Expr) : MetaM (Expr × Option Expr) := do
  let .const r us := e.getAppFn | throwError "{e}"
  let some (.recInfo R) := (← getEnv).find? r | throwError "{r} is not a recursor"
  let as := e.getAppArgs
  let k := R.numParams + R.numMotives + R.numMinors
  let rest := as.extract (k + R.numIndices + 1) as.size
  let ty ← inferType e
  let sizes ← forallTelescope (← inferType e.getAppFn) fun xs _ => (xs.extract (R.numParams + R.numMotives) k).mapM
    fun x => do return (← inferType x).getNumHeadForalls
  let mut minors := #[]
  for i in [0:R.numMinors] do
    let some ru := R.rules[i]? | throwError "{r}"
    let v := as[R.numParams + R.numMotives + i]!
    let m ← forallBoundedTelescope (← inferType v) sizes[i]! fun xs _ => do
      let b ← Core.betaReduce (v.beta (xs ++ rest))
      if (xs.extract ru.nfields xs.size).any fun z => b.containsFVar z.fvarId! then throwError "{r} is a recursion"
      mkLambdaFVars (xs.extract 0 ru.nfields) b
    minors := minors.push m
  let motive ← lambdaTelescope as[R.numParams]! fun xs _ => mkLambdaFVars (xs.extract 0 (R.numIndices + 1)) ty
  let e' := mkAppN (mkConst (r.getPrefix ++ `casesOn) ((← getLevel ty) :: us.tail!)) (as.extract 0 R.numParams ++ #[motive] ++
    as.extract k (k + R.numIndices + 1) ++ minors)
  if rest.isEmpty then return (e', none)
  return (e', some (← byCasesOn (← mkEq e e') as[k + R.numIndices]!))

def rflOf (a : Expr) : MetaM Expr := mkEqRefl a

/-- The value of a closed number. -/
def evalNat? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasExprMVar then return none
  return (← withTransparency .all (whnf e)).rawNatLit?

def natOf (e : Expr) : MetaM Expr := do match ← evalNat? e with
  | some v => return mkNatLit v
  | none => instantiateMVars e

/-- The largest `r` for which `σ.Slow r` was needed, and the proofs from `h`. -/
def settleSlow (goals : Array MVarId) (h : Expr) (r : MVarId) : MetaM Unit := do
  let mut top := 0
  for g in goals do
    let some v ← evalNat? (← g.getType).appArg! | throwError "Slow"
    top := max top v
  r.assign (mkNatLit top)
  for g in goals do
    g.assign (← mkAppM ``Setting.Slow.mono #[h, ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
      (← mkEq (mkApp2 (mkConst ``Nat.ble) (← instantiateMVars (← g.getType)).appArg! (mkNatLit top)) (mkConst ``Bool.true))])

theorem le1 (a b : ℕ) : a ≤ max a b := Nat.le_max_left a b
theorem le2 (a b : ℕ) : b ≤ max a b := Nat.le_max_right a b
theorem le3 {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) : a ≤ c := Nat.le_trans h h'

/-- The maximum `s` of the `r` in the goals `r ≤ X`, and the proofs, from the proof `le s` of `s ≤ X`. A maximum, not a sum: so a constant may
bound itself in a recursion. -/
def settle (goals : Array MVarId) (le : Expr → MetaM Expr) : MetaM Unit := do
  let left (g : MVarId) : MetaM Expr := do natOf (← instantiateMVars (← g.getType)).appFn!.appArg!
  let mut rs : Array Expr := #[]
  let mut top := 0
  for g in goals do
    let r ← left g
    match r.nat? with
    | some v => top := max top v
    | none => unless rs.contains r do rs := rs.push r
  let mut sums : Array Expr := #[mkNatLit top]
  for r in rs do sums := sums.push (← inferType (mkApp2 (mkConst ``le1) sums.back! r)).appArg!
  let last ← le sums.back!
  let last' := (← instantiateMVars (← inferType last)).appArg!
  let mut up : Array Expr := #[last]
  for i in [0:rs.size] do
    let j := rs.size - 1 - i
    up := up.push (mkApp5 (mkConst ``le3) sums[j]! sums[j+1]! last' (mkApp2 (mkConst ``le1) sums[j]! rs[j]!) up.back!)
  for g in goals do
    let r ← left g
    if r.nat?.isSome then
      let p := mkApp5 (mkConst ``le3) r sums[0]! last' (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) r sums[0]! (← mkEqRefl (mkConst ``Bool.true))) up.back!
      g.assign (← mkExpectedTypeHint p (← g.getType))
    else
      let some i := rs.findIdx? (· == r) | throwError "settle"
      g.assign (mkApp5 (mkConst ``le3) r sums[i+1]! last' (mkApp2 (mkConst ``le2) sums[i]! r) up[rs.size - 1 - i]!)

/-- `x ≤ y'`, where `y` is a numeral or `y'` itself. -/
def byComputation (x y y' : Expr) : MetaM Expr := do
  let p ← mkAppM ``Nat.le_of_ble_eq_true #[← mkExpectedTypeHint (← rflOf (mkConst ``Bool.true)) (← mkEq (mkApp2 (mkConst ``Nat.ble) x y) (mkConst ``Bool.true))]
  mkExpectedTypeHint p (← mkAppM ``LE.le #[x, y'])

/-- Constants that bound each other: if there are no parameters, the least solution, by iteration. -/
def fixpoint (left : Array Expr) (goals : Array (Expr × Expr)) : MetaM (Option (Array Nat)) := do
  let mut vs := left.map fun _ => 0
  for _ in [0:100] do
    let mut ws := vs
    let now (e : Expr) : Expr := e.replace fun x => (left.findIdx? (· == x)).map fun i => mkNatLit vs[i]!
    for (r, x) in goals do
      let some i := left.findIdx? (· == x) | continue
      let some v ← evalNat? (now r) | return none
      ws := ws.modify i (max v)
    if ws == vs then return some vs
    vs := ws
  return none

/-- All constants. `bounds`: the constants `X` that are given, each with an unknown `r` and a proof of `r ≤ X`.
`named x s` is what is put in place of the value `s` of `x`. -/
def settleAll (named : Expr → Expr → MetaM Expr) (s : Open) (slow : Expr) (room : MVarId) (bounds : Array (Expr × MVarId × Expr)) : MetaM Unit := do
  let (sl, le) := (← s.goals.mapM fun g => do return (g, ← instantiateMVars (← g.getType))).partition (·.2.isAppOf ``Setting.Slow)
  settleSlow (sl.map (·.1)) slow room
  -- some have become constants of a state that is given
  let mut left ← s.fresh.filterM fun x => return !(← x.mvarId!.isAssigned)
  let mut le := le.map (·.1)
  while !left.isEmpty do
    let mut next := #[]
    for x in left do
      let mine ← le.filterM fun g => do return (← instantiateMVars (← g.getType)).appArg! == x
      let ready ← mine.allM fun g => do
        let r := (← instantiateMVars (← g.getType)).appFn!.appArg!
        return !(left.any fun y => r.find? (· == y) |>.isSome) || r == x
      if ready then
        let isOwn (g : MVarId) : MetaM Bool := do return (← instantiateMVars (← g.getType)).appFn!.appArg! == x
        for g in ← mine.filterM isOwn do g.assign (← mkAppM ``le_refl #[x])
        settle (← mine.filterM fun g => do return !(← isOwn g)) fun s => do x.mvarId!.assign (← named x s); mkAppM ``le_refl #[s]
        le := le.filter fun g => !mine.contains g
      else next := next.push x
    if next.size == left.size then
      let both ← le.mapM fun g => do let t ← instantiateMVars (← g.getType); return (t.appFn!.appArg!, t.appArg!)
      if let some vs ← fixpoint left both then
        for x in left, v in vs do x.mvarId!.assign (← named x (mkNatLit v))
        for x in left, v in vs do
          let X ← instantiateMVars x
          let mine ← le.filterM fun g => do return (← instantiateMVars (← g.getType)).appArg! == X
          settle mine fun s => byComputation s (mkNatLit v) X
          le := le.filter fun g => !mine.contains g
        left := #[]; continue
      let open_ ← le.filterM fun g => do let t ← instantiateMVars (← g.getType); return left.contains t.appArg! && left.any fun y => (t.appFn!.appArg!.find? (· == y)).isSome
      throwError "the constants {left} depend on each other: {← open_.mapM fun g => do instantiateMVars (← g.getType)}"
    left := next
  for (x, r, h) in bounds do
    let mine ← le.filterM fun g => do return (← instantiateMVars (← g.getType)).appArg! == x
    settle mine fun s => do r.assign s; return h
    le := le.filter fun g => !mine.contains g
  -- between constants that are known
  for g in le do
    let t ← instantiateMVars (← g.getType)
    let (x, y) := (t.appFn!.appArg!, t.appArg!)
    if let (some a, some b) := (← evalNat? x, ← evalNat? y) then if a ≤ b then g.assign (← byComputation x y y)
  le ← le.filterM fun g => return !(← g.isAssigned)
  unless le.isEmpty do throwError "no constant for {← le.mapM fun g => do instantiateMVars (← g.getType)}"

end RangeLIS.Machine.Tr
