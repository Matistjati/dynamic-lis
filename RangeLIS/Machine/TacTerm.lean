import RangeLIS.Machine.TacConst

/-!
# The translator: case distinctions as terms, closed numbers, and the values of the constants
-/

set_option autoImplicit false

open Lean Meta Elab Command

namespace RangeLIS.Machine.Tr

/-- `E` stores a record of functions, and the constants of these functions are known. -/
def recordOf (E : Expr) : MetaM Bool := do
  let some (.str c "ty") := E.getAppFn.constName? | return false
  let T := c.replacePrefix `RangeLIS.Machine.C .anonymous
  unless T != c && isStructure (← getEnv) T do return false
  let is ← forallTelescope (← getConstInfo E.getAppFn.constName!).type fun xs _ => xs.zipIdx.filterMapM fun (x, i) => do
    return if (← x.fvarId!.getUserName).eraseMacroScopes matches `fk | `fK then some i else none
  let ks := is.map fun i => E.getAppArgs[i]!
  if ks.isEmpty then return false
  ks.allM fun k => do let k ← instantiateMVars k; if k.isMVar then k.mvarId!.isReadOnlyOrSyntheticOpaque else return true

/-- The record `r` as the record of its fields: so each function may get larger constants. -/
def recordEta (r : Expr) : MetaM Expr := do
  let t ← whnfR (← inferType r)
  let some T := t.getAppFn.constName? | throwError "{t} is not a record"
  let ctor := getStructureCtor (← getEnv) T
  let fields ← (getStructureFields (← getEnv) T).mapM fun f => mkProjection r f
  return mkAppN (mkConst ctor.name t.getAppFn.constLevels!) (t.getAppArgs ++ fields)

/-- The proof of part `i` of a conjunction. -/
def part (i : Nat) (p : Expr) : List Expr → Expr
  | [] | [_] => p
  | S :: Ss =>
    let T := conj Ss
    match i with
    | 0 => mkApp3 (mkConst ``And.left) S T p
    | i + 1 => part i (mkApp3 (mkConst ``And.right) S T p) Ss
where conj : List Expr → Expr
  | [] => mkConst ``True
  | [S] => S
  | S :: Ss => mkApp2 (mkConst ``And) S (conj Ss)

/-- Domains in `t` that nothing determines become parameters. -/
def float (t : Expr) : M Expr := do
  for m in ← getMVars t do
    let τ ← instantiateMVars (← m.getType)
    unless isDom τ do continue
    if ← m.isReadOnlyOrSyntheticOpaque then continue
    let c ← read
    -- it may depend on the variables on the way that its type speaks of
    let fv := (collectFVars {} τ).fvarSet
    let ys := c.args.filter fun x => !c.args₀.contains x && fv.contains x.fvarId!
    let τ ← mkForallFVars ys τ
    -- all calls of a function in one definition have the same
    let mut u := (← m.getDecl).userName
    if u.isAnonymous then u := .num `new (← get).used; modify fun s => { s with used := s.used + 1 }
    if let some (_, x) ← c.floats.findM? fun (v, x) => do if u == v then isDefEq (← inferType x) τ else return false then m.assign (mkAppN x ys)
    else
      let τ' ← mkLambdaFVars c.args₀ τ
      if τ'.hasFVar then throwError "the domain {mkMVar m} : {τ} is not determined"
      needFloat.set (some (u, τ')); throwError "one more domain: {τ}"
  instantiateMVars t

/-- A side condition that is not in the context. It becomes a condition on the arguments (`Safe`): what is known about the values in between are
the equations and tests on the way. -/
def side (g : MVarId) (self := false) : M Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if (← read).delay then
    let isOpen (m : MVarId) : M Bool := do return isDom (← instantiateMVars (← m.getType)) && !(← m.isReadOnlyOrSyntheticOpaque)
    if ← (← getMVars t).anyM isOpen then
      let c ← read
      modify fun s => { s with wait := s.wait.push (.side g c self) }; return
  let t ← float t
  if t.isConstOf ``True then g.assign (mkConst ``True.intro); return
  let g ← g.replaceTargetDefEq t
  -- not with a hypothesis `?D x`: the unifier would choose the domain `?D`
  for d in ← getLCtx do
    if d.isImplementationDetail || (← instantiateMVars d.type).getAppFn.isMVar || !(← isProp d.type) then continue
    if ← isDefEq d.type t then g.assign d.toExpr; return
  let c ← read
  let mut budgets : Array FVarId := #[]
  let mut props : Array Expr := #[]
  let mut vars : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || c.base.1.contains d.fvarId || c.top.contains d.fvarId then continue
    let td ← instantiateMVars d.type
    if td.isConstOf ``V then continue
    unless ← isProp td do vars := vars.push d.toExpr; continue
    if td.isAppOf ``Ty.R || (td.find? fun e => e.isConstOf ``Cert || e.isConstOf ``Setting.lim).isSome then continue
    if (td.isAppOf ``LT.lt || td.isAppOf ``LE.le) && td.appFn!.appArg!.isFVar && td.appArg!.isFVar then
      let r := td.appArg!.fvarId!
      if budgets.contains r || ((c.base.1.contains r || c.top.contains r) && !c.args.contains td.appArg!) then budgets := budgets.push td.appFn!.appArg!.fvarId!; continue
    props := props.push d.toExpr
  -- the variables that are spoken of; the equation `x = t` of a value is left out if `x` is not used (`t` has no variables that come after `x`)
  let index (x : Expr) : MetaM Nat := return (← x.fvarId!.getDecl).index
  let defOf (p : Expr) : MetaM (Option Expr) := do
    let some (_, x, t) := (← instantiateMVars (← inferType p)).eq? | return none
    unless x.isFVar && vars.contains x do return none
    let i ← index x
    if ← (collectFVars {} t).fvarIds.anyM fun y => return (← index (mkFVar y)) > i then return none
    return some x
  let defs ← props.mapM fun p => do return (p, ← defOf p)
  let mut kept := (defs.filter (·.2.isNone)).map (·.1)
  let ts ← kept.mapM fun p => do instantiateMVars (← inferType p)
  let mut need := (ts.push t).foldl (fun s e => collectFVars s e) ({} : CollectFVars.State)
  let mut keep := #[]
  for x in vars.reverse do
    if need.fvarSet.contains x.fvarId! then
      keep := keep.push x; need := collectFVars need (← instantiateMVars (← inferType x))
      for (p, y) in defs do
        if y == some x then kept := kept.push p; need := collectFVars need (← instantiateMVars (← inferType p))
  props := kept
  let locals := (keep ++ props).map (·.fvarId!)
  let sorted := ((← getLCtx).foldl (fun r d => if locals.contains d.fvarId then r.push d.toExpr else r) #[] : Array Expr)
  let S ← instantiateMVars (← mkForallFVars sorted t)
  if let some x := (collectFVars {} S).fvarIds.find? fun x => !(c.args.contains (mkFVar x) || c.floats.any (·.2 == mkFVar x)) then
    throwError "the side condition {t} depends on {mkFVar x}"
  if !self && S.hasExprMVar then throwError "the side condition {S} is not known"
  let h ← withLCtx c.base.1 c.base.2 (mkFreshExprSyntheticOpaqueMVar S)
  modify fun s => { s with sides := s.sides.push h.mvarId! }
  g.assign (mkAppN h sorted)

/-- The domain `D xs` of a `fun` is the conjunction of the conditions `sides` of its body, which were found from `h : D xs`. -/
def closeDomain (D : MVarId) (xs : Array Expr) (h : FVarId) (sides : Array MVarId) : M Unit := do
  let types := (← sides.mapM fun h => do instantiateMVars (← h.getType)).toList
  if let some S := types.find? (·.hasExprMVar) then throwError "the condition {S} in a function is not known"
  D.assign (← mkLambdaFVars xs (part.conj types))
  for h' in sides, i in [0:sides.size] do h'.assign (part i (mkFVar h) types)

/-- The body of a `fun` is done. If the domain was determined from outside, the conditions of the body are conditions like others. -/
def finish (D : MVarId) (xs : Array Expr) (h : FVarId) (c : Ctx) (sides : Array MVarId) : M Unit := do
  if ← D.isAssigned then for g in sides do withReader (fun _ => c) (side g)
  else closeDomain D xs h sides

/-- What was kept is looked at again. Returns whether something was settled. -/
partial def again (delay : Bool) : M Bool := do
  let ws := (← get).wait
  modify fun s => { s with wait := #[] }
  let mut done := false
  for w in ws do
    if done && !delay then modify fun s => { s with wait := s.wait.push w }; continue
    let k := (← get).wait.size
    one w
    if (← get).wait.size == k then done := true
  return done
where
  one : Wait → M Unit
  | .side g c self => withReader (fun _ => { c with delay }) (side g self)
  | .dom g D xs h c old rest => g.withContext do
    let s ← get
    set { s with sides := old, wait := #[] }
    for w in rest do one w
    let s' ← get
    set { s' with sides := s.sides, wait := s.wait }
    if !s'.wait.isEmpty then modify fun t => { t with wait := t.wait.push (.dom g D xs h c s'.sides s'.wait.toList) }
    else finish D xs h { c with delay } s'.sides

/-- At the end everything is determined; what is not becomes a parameter, one after the other. -/
partial def flush : M Unit := do
  if (← get).wait.isEmpty then
    for x in (← get).soft do
      let x ← instantiateMVars x
      if x.isMVar then unless ← x.mvarId!.isReadOnlyOrSyntheticOpaque do x.mvarId!.assign (← freshNat)
    return
  unless ← again true do discard <| again false
  flush

/-- Is one of the arguments of `c` a program? -/
def takesSteps (c : Name) : MetaM Bool := do
  forallTelescope (← getConstInfo c).type fun xs _ => xs.anyM fun x => do return (← inferType x).isAppOf ``Steps

/-- `(if c then f else g) x …` as `if c then f x … else g x …`, and the proof that they are equal. -/
def choice (e : Expr) : MetaM (Expr × Expr) := do
  let c := e.getAppFn.constName!
  let bs := e.getAppArgs
  let mut pf ← mkEqRefl (mkAppN e.getAppFn (bs.extract 0 5))
  for x in bs.extract 5 bs.size do
    let h ← mkCongrFun pf x
    let some (_, _, y) := (← inferType h).eq? | throwError "ite"
    let ys := y.getAppArgs
    pf ← mkEqTrans h (← mkAppOptM (if c == ``ite then ``Rule.iteApp else ``Rule.diteApp) #[none, none, some ys[1]!, some ys[2]!, some ys[3]!, some ys[4]!, some x])
  let some (_, _, e') := (← inferType pf).eq? | throwError "ite"
  return (← Core.betaReduce e', pf)

/-- `e` is a `fun`: the constants of its type and how its argument is stored are known afterwards. -/
def funConsts (as : Array Expr) (e : Expr) : M Unit := do
  let E ← instantiateMVars as[7]!
  -- what it returns may be kept
  if E.isMVar then E.mvarId!.assign (← mkTy (← inferType e) (state := true))
  let E ← instantiateMVars E
  unless E.isAppOfArity ``Ty.fn 8 do throwError "a function {e} where {E} is expected"
  for i in [3, 4] do
    let k := E.getAppArgs[i]!
    if k.isMVar then unless ← k.mvarId!.isReadOnlyOrSyntheticOpaque do k.mvarId!.assign (← freshNat)
  let A := E.getAppArgs[5]!
  if A.isMVar then A.mvarId!.assign (← mkTy e.bindingDomain!)
  -- how its argument is stored must be known now
  for m in ← getMVars A do
    let t ← instantiateMVars (← m.getType)
    if t.isAppOf ``Ty then m.assign (← mkTy t.appArg!)

/-- What is known about the variable `x` with the budget of the goal, its value, and where this is in the environment. -/
def known (as : Array Expr) (x : FVarId) : M (LocalDecl × Expr × List Bool) := do
  let n := as[1]!
  let some d ← (← getLCtx).findDeclRevM? fun d => do
      let t ← instantiateMVars d.type
      return if t.isAppOf ``Ty.R && t.getAppArgs[2]! == n && t.getAppArgs[3]! == mkFVar x then some d else none
    | throwError "nothing is known about the variable {mkFVar x} with the budget {n}"
  let v := (← instantiateMVars d.type).getAppArgs[4]!
  let some p := pathTo v as[3]! | throwError "{v} is not in the environment"
  return (d, v, p)

/-- Why the rule `r` does not fit. -/
def whyNot (g : MVarId) (r : Expr) : MetaM MessageData := do
  let (_, _, b) ← forallMetaTelescope (← inferType r)
  let t ← instantiateMVars (← g.getType)
  let mut l := (b.getAppArgs[5]!.getAppArgs.zip t.getAppArgs[5]!.consumeMData.getAppArgs).push (← inferType b.getAppArgs[7]!, ← inferType t.getAppArgs[7]!)
  l := l.push (b.getAppArgs[7]!, t.getAppArgs[7]!)
  for (x, y) in l do unless ← isDefEq x y do return m!"{← instantiateMVars x}\nis not\n{← instantiateMVars y}"
  return m!"?"

/-- `Ty.Le A B`. -/
partial def lePf (A B : Expr) : M Expr := do
  if ← withReducible (isDefEq A B) then return ← mkAppM ``Ty.Le.refl #[A]
  if A.isAppOfArity ``Ty.at 3 && B.isAppOfArity ``Ty.at 3 then
    return ← mkAppM ``Ty.Le.at #[A.appArg!, ← lePf A.appFn!.appArg! B.appFn!.appArg!]
  if let some (.str T "ty") := A.getAppFn.constName? then if (← getEnv).contains (T ++ `le) && B.isAppOf (T ++ `ty) then
    let (x, y) := (A.getAppArgs, B.getAppArgs)
    let place (u : Name) : MetaM Nat := do
      let some i ← forallTelescope (← getConstInfo (T ++ `ty)).type fun xs _ => xs.findIdxM? fun x => return (← x.fvarId!.getUserName).eraseMacroScopes == u
        | throwError "{T} has no {u}"
      return i
    let (i, j) := (← place `fk, ← place `fK)
    let hk ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[x[i]!, y[i]!])
    let hK ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[x[j]!, y[j]!])
    push hk.mvarId!; push hK.mvarId!
    let some pf ← byName (T ++ `le) [(`hk, hk), (`hK, hK)] (← mkAppM ``Ty.Le #[A, B]) | throwError "{A} is not {B}"
    return pf
  unless A.isAppOfArity ``Ty.fn 8 && B.isAppOfArity ``Ty.fn 8 do throwError "{A} is not {B}"
  let (x, y) := (A.getAppArgs, B.getAppArgs)
  let h' ← lePf y[5]! x[5]!
  let (hD, h) ← withLocalDeclD `a x[0]! fun a => do
    let (d, d') := ((mkApp x[6]! a).headBeta, (← instantiateMVars (mkApp y[6]! a)).headBeta)
    let same ← isDefEq d' d
    let d' ← if same then pure d' else float d'
    let hD ← if same then withLocalDeclD `h d fun h => mkLambdaFVars #[a, h] h
      else do
        let g ← mkFreshExprSyntheticOpaqueMVar (← mkArrow d' d)
        let (_, g') ← g.mvarId!.intro1
        side g'
        mkLambdaFVars #[a] (← instantiateMVars g)
    return (hD, ← mkLambdaFVars #[a] (← lePf (mkApp x[7]! a).headBeta (mkApp y[7]! a).headBeta))
  -- constants that are not known yet are taken over
  let lt (i : Nat) : MetaM Unit := do
    let y := ← instantiateMVars y[i]!
    if y.isMVar then unless ← y.mvarId!.isReadOnlyOrSyntheticOpaque do y.mvarId!.assign x[i]!
  lt 3; lt 4
  let hk ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[x[3]!, y[3]!])
  let hK ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[x[4]!, y[4]!])
  push hk.mvarId!; push hK.mvarId!
  let some pf ← byName ``Ty.Le.fn [(`h', h'), (`hD, hD), (`h, h), (`hk, hk), (`hK, hK)] (← mkAppM ``Ty.Le #[A, B]) | throwError "{A} is not {B}"
  return pf

partial def numeral (g : MVarId) (as : Array Expr) (e : Expr) : M Unit := do
  let r := if (← whnfR as[4]!).isConstOf ``Nat then ``Rule.natLit else ``Rule.intLit
  let p ← mkAppOptM r #[as[0]!, as[1]!, as[2]!, as[3]!, e]
  let t := (← inferType p).bindingDomain!
  let p := mkApp p (← mkDecideProof t)
  unless ← isDefEq (← inferType p) (mkAppN (mkConst ``Cert) as) do throwError "a number {e} where {as[7]!} is expected"
  g.assign p

end RangeLIS.Machine.Tr
