import RangeLIS.Machine.TacTerm

/-!
# The translator, 2: from a Lean term to a program and the proof that it computes it

`solve` takes a goal `Cert σ n K ρ e ?c ?E ?k` with a known term `e` and finds the program `?c`, how the result is stored and the constant `?k`, by
applying the rules with the label `cert`. Whatever it makes is checked by the kernel.
-/

set_option autoImplicit false

open Lean Meta Elab Command

namespace RangeLIS.Machine.Tr

mutual

partial def solve (g : MVarId) : M Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  if t.isForall then
    let (x, g) ← g.intro1
    let tx ← g.withContext do return (← instantiateMVars (← x.getType)).headBeta
    if tx.getAppFn.isMVar && isDom (← inferType tx.getAppFn) then
      unless ← tx.getAppFn.mvarId!.isReadOnlyOrSyntheticOpaque do return ← inDomain g x tx
    let isB := (tx.isAppOf ``LT.lt || tx.isAppOf ``LE.le) && tx.getAppArgs[0]!.isConstOf ``Nat && tx.getAppArgs[2]!.isFVar && tx.getAppArgs[3]!.isFVar
    let isN := tx.isAppOfArity ``Eq 3 && tx.appArg!.isAppOf ``Setting.lim && tx.appFn!.appArg!.isFVar
    solve (← if isB then lower g x else if isN then atLim g tx.appFn!.appArg! else pure g)
  else if let some as := certOf t then
    let e := as[5]!.consumeMData.headBeta
    try cert (← if as[5]! == e then pure g else restate g as e) (as.set! 5 e) e catch ex =>
      if (← ex.toMessageData.toString).length > 3000 then throw ex
      throwError "{ex.toMessageData}\nin {e}"
  else if t.isAppOf ``LE.le then (if t.appArg!.isAppOf ``Setting.lim then side g else push g)
  else if t.isAppOf ``Setting.Slow then push g
  else if t.isAppOf ``Setting.Room then
    let some (h, R) := (← read).room | throwError "Room"
    let le ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[t.appArg!, R])
    push le.mvarId!
    g.assign (← mkAppM ``Setting.Room.mono #[h, le])
  else if t.isConstOf ``True then g.assign (mkConst ``True.intro)
  else side g

/-- The body of a `fun` whose domain `d = D x₁ … xₘ` is not known: it becomes the conjunction of what the body needs. `h : d`. -/
partial def inDomain (g : MVarId) (h : FVarId) (d : Expr) : M Unit := g.withContext do
  let (D, xs) := (d.getAppFn.mvarId!, d.getAppArgs)
  let decl ← D.getDecl
  let mut l := decl.lctx
  for x in xs.push (mkFVar h) do l := l.addDecl (← x.fvarId!.getDecl)
  -- the budgets are no variables of the program
  let c ← read
  let mut budgets : Array Expr := #[]
  for x in decl.lctx do
    let t ← instantiateMVars x.type
    if t.isAppOf ``Ty.R then budgets := budgets.push t.getAppArgs[2]!
  let mine := decl.lctx.foldl (fun r x => if x.isImplementationDetail || budgets.contains x.toExpr || x.type.isConstOf ``V ||
    (c.base.1.contains x.fvarId || c.top.contains x.fvarId) && !c.args.contains x.toExpr then r else r.push x.toExpr) (#[] : Array Expr)
  let s ← getModify fun s => { s with sides := #[], wait := #[] }
  let c' := { c with base := (l, decl.localInstances), args := c.args ++ mine.filter (!c.args.contains ·) ++ xs }
  withReader (fun _ => c') do solve g
  let s' ← get
  set { s' with sides := s.sides, wait := s.wait }
  if s'.wait.isEmpty then finish D xs h c s'.sides
  else modify fun t => { t with wait := t.wait.push (.dom g D xs h c s'.sides s'.wait.toList) }

/-- Apply a rule and solve its hypotheses, in their order. `late`: how the result is stored is compared after the first hypothesis. -/
partial def rule (g : MVarId) (r : Expr) (pre : List (Name × Expr) := []) (late := false) : M Bool := do
  let (xs, bis, b) ← forallMetaTelescope (← inferType r)
  for x in xs do
    let u := (← x.mvarId!.getDecl).userName
    match pre.find? fun p => p.1 == u with
    | some p => x.mvarId!.assign p.2
    | none => pure ()
  -- the terms first, argument by argument: the unifier would unfold a case distinction on a pair
  let (l, e) := (b.getAppArgs[5]!.consumeMData, (← instantiateMVars (← g.getType)).getAppArgs[5]!.consumeMData)
  if l.getAppFn.isConst && l.getAppFn.constName? == e.getAppFn.constName? && l.getAppNumArgs == e.getAppNumArgs then
    for x in l.getAppArgs, y in e.getAppArgs do unless ← isDefEq x y do return false
  let E := (← instantiateMVars (← g.getType)).getAppArgs[7]!
  let agree : MetaM Unit := do
    let E' := (← instantiateMVars b.getAppArgs[7]!).headBeta
    unless ← isDefEq E' E do throwError "{E'} is not {← instantiateMVars E}"
  unless ← isDefEq (if late then mkAppN b.getAppFn (b.getAppArgs.set! 7 E) else b) (← g.getType) do return false
  -- a domain is known by the function whose parameter it is
  if let some f := r.getAppFn.constName? then if (`RangeLIS.Machine.C).isPrefixOf f then for x in xs do
    if isDom (← inferType x) then x.mvarId!.setUserName (f ++ (← x.mvarId!.getDecl).userName.eraseMacroScopes)
  -- the constant of work that is put off
  for x in xs do if (← x.mvarId!.getDecl).userName == `dK then x.mvarId!.assign (← freshNat)
  -- the functions that the operations of an argument are given have constants of their own, if it is not a variable
  for x in xs do
    let u := toString (← x.mvarId!.getDecl).userName.eraseMacroScopes
    unless u.endsWith "_gk" || u.endsWith "_gK" do continue
    if ← x.mvarId!.isAssigned then continue
    let some y ← xs.findM? fun y => do return toString (← y.mvarId!.getDecl).userName.eraseMacroScopes == u.dropEnd 3 | continue
    unless (← instantiateMVars y).isFVar do x.mvarId!.assign (← freshNat)
  -- the constants of a record that is made here
  let made := (← getEnv).find? (l.getAppFn.constName?.getD .anonymous) matches some (.ctorInfo _)
  for x in xs do
    unless made do break
    let u := (← x.mvarId!.getDecl).userName
    unless ← x.mvarId!.isAssigned do if let some k := ← shared u then x.mvarId!.assign k
    if u == `fk || u == `fK || u == `r_fk || u == `r_fK then
      let v ← instantiateMVars x
      if v.isMVar then unless ← v.mvarId!.isReadOnlyOrSyntheticOpaque do v.mvarId!.assign (← freshNat)
  -- deferred work that is not kept in a state has a constant of its own
  if r.getAppFn.isConstOf `RangeLIS.Machine.LaterRule.defer then for x in xs do if (← x.mvarId!.getDecl).userName == `fK then
    let v ← instantiateMVars x
    if v.isMVar then unless ← v.mvarId!.isReadOnlyOrSyntheticOpaque do v.mvarId!.assign (← constL)
  let mut todo := #[]
  let mut late := late
  for (x, bi) in xs.zip bis do
    if bi.isInstImplicit then todo := todo.push x.mvarId!; continue
    if ← x.mvarId!.isAssigned then continue
    if ← isProp (← inferType x) then
      solve x.mvarId!
      if late then agree; late := false
  for x in xs do
    -- the unifier may have put a new variable with fewer locals in its place
    let y ← instantiateMVars x
    unless y.isMVar do continue
    let tx ← instantiateMVars (← inferType y)
    if tx.isAppOf ``Ty then unless ← y.mvarId!.isReadOnlyOrSyntheticOpaque do y.mvarId!.assign (← mkTy tx.appArg! (state := true))
    let u := (← x.mvarId!.getDecl).userName
    unless ← y.mvarId!.isReadOnlyOrSyntheticOpaque do if let some k := ← shared u then y.mvarId!.assign k
  for x in todo do
    let i ← instOf (← x.getType)
    unless ← isDefEq (mkMVar x) i do throwError "an instance {i} does not fit"
  -- domains that are still open; at the end `True`
  for x in xs do
    let y ← instantiateMVars x
    if y.isMVar && isDom (← inferType y) then unless ← y.mvarId!.isReadOnlyOrSyntheticOpaque do modify fun s => { s with doms := s.doms.push (y, false) }
  g.assign (mkAppN r xs)
  return true

/-- `e` is a `fun`. If the constants of its type are not known, they are new. -/
partial def lambda (g : MVarId) (as : Array Expr) (e : Expr) : M Unit := do
  funConsts as e
  unless ← rule g (← mkConstWithFreshMVarLevels ``Cert.lamUp) do throwError "a function {e} where {← instantiateMVars as[7]!} is expected"

/-- `e` is a call of the function itself. -/
partial def selfCall (g : MVarId) (as : Array Expr) (e : Expr) (S : Self) : M Unit := g.withContext do
  let n := as[1]!
  let some lt ← (← getLCtx).findDeclM? fun d => do
      let t ← instantiateMVars d.type
      return if t.isAppOfArity ``LT.lt 4 && t.getAppArgs[2]! == n && t.getAppArgs[3]! == S.top then some d.toExpr else none
    | throwError "a recursive call before the first tick: {e}"
  let (xs, _, b) ← forallMetaTelescope (← inferType (mkApp2 S.hyp n lt))
  let H := mkAppN (mkApp2 S.hyp n lt) xs
  let some bs := certOf b | throwError "self: {b}"
  unless ← isDefEq bs[5]! e do throwError "self: {bs[5]!} is not {e}"
  side xs[xs.size - 3]!.mvarId! true
  -- `H u hu`: the last two variables are the code of the arguments and what is known about it
  let hu := (← instantiateMVars (← inferType xs.back!)).getAppArgs
  let he ← mkLambdaFVars (xs.extract (xs.size-2) xs.size) H
  let ca ← mkFreshExprMVar (mkConst ``V); let ka ← mkFreshExprMVar (mkConst ``Nat)
  let ha ← mkFreshExprMVar (mkAppN (mkConst ``Cert) #[as[0]!, n, as[2]!, as[3]!, hu[0]!, hu[3]!, ca, hu[1]!, ka])
  solve ha.mvarId!
  let some p := pathTo S.s as[3]! | throwError "self: the closure is not in the environment"
  let l := mkRawNatLit (3 * p.length + 6)
  let some pf ← byName ``Cert.self [(`s, S.s), (`k, l), (`ha, ha), (`p, toExpr p), (`hp, ← rflOf (mkConst ``Bool.true)), (`hs, ← rflOf S.s), (`he, he),
    (`hk, ← rflOf l)] (mkAppN (mkConst ``Cert) as) | throwError "self: {e}"
  g.assign pf

partial def cert (g : MVarId) (as : Array Expr) (e : Expr) : M Unit := do
  let env ← getEnv
  let again (e' : Expr) : M Unit := do cert (← restate g as e'.headBeta) as e'.headBeta
  -- `pf : e = e'`
  let byEq (e' pf : Expr) : M Unit := do
    let g' ← mkFreshExprSyntheticOpaqueMVar (mkAppN (mkConst ``Cert) (as.set! 5 e'))
    let some r ← byName ``Cert.eq [(`h, pf), (`h', g')] (mkAppN (mkConst ``Cert) (as.set! 5 e)) | throwError "{e} is not {e'}"
    g.assign r
    cert g'.mvarId! as e'
  let isAt := (← instantiateMVars as[7]!).isAppOf ``Ty.at
  if isAt && !e.isFVar then
    if ← rule g (← mkConstWithFreshMVarLevels ``Rule.freeze) then return
    throwError "freeze"
  match e with
  | .fvar x =>
    let t0 ← whnfR (← inferType e)
    let (d, v, p) ← known as x
    let have_ := (← instantiateMVars d.type).getAppArgs[1]!
    let bare (E : Expr) := if E.isAppOf ``Ty.at then E.appFn!.appArg! else E
    -- a function, or a record of functions, may have a larger domain than is needed; what contains such a record may not
    let want := bare (← instantiateMVars as[7]!)
    let other ← if t0.isForall || (← recordOf want) then pure #[] else clash (bare have_) want
    unless other.isEmpty do needFix.set other; throwError "the variable {e} needs other domains: {other}"
    if !isAt && have_.isAppOf ``Ty.at && !(← instantiateMVars as[7]!).isMVar then
      let E ← instantiateMVars as[7]!
      if ← recordOf E then unless ← withReducible (isDefEq E have_.appFn!.appArg!) do return ← again (← recordEta e)
      if ← rule g (← mkConstWithFreshMVarLevels ``Rule.thaw) then return
      throwError "thaw"
    let other ← if isAt && have_.isAppOf ``Ty.at then do
      let E ← instantiateMVars as[7]!
      if ← recordOf E.appFn!.appArg! then pure !(← withReducible (isDefEq E have_)) else pure false else pure false
    if other || isAt && !have_.isAppOf ``Ty.at then
      if ← rule g (← mkConstWithFreshMVarLevels ``Rule.freeze) then return
      throwError "freeze"
    if ← recordOf (← instantiateMVars as[7]!) then unless ← withReducible (isDefEq as[7]! have_) do return ← again (← recordEta e)
    -- a function that has other constants than it should have
    if t0.isForall && !(← isDefEq as[7]! have_) then return ← upcast g as e
    let l := mkRawNatLit (3 * p.length + 1)
    let some pf ← byName ``Cert.var [(`h, d.toExpr), (`p, toExpr p), (`k, l), (`hp, ← rflOf (mkConst ``Bool.true)), (`e, ← rflOf v), (`hk, ← rflOf l)]
      (mkAppN (mkConst ``Cert) as) | throwError "the variable {e} is stored as {d.type}, not {as[7]!}"
    g.assign pf
  | .lam .. => lambda g as e
  | .letE n t v b _ =>
    let tt ← whnfR t
    if (← isProp t) || tt.isSort || tt.isForall || tt.isAppOf ``Steps then return ← again (b.instantiate1 v)
    let e' := mkApp (.lam n t b .default) v
    let g ← restate g as e'
    let r ← mkConstWithFreshMVarLevels ``Cert.letE
    -- a record of functions is known for the largest budget
    let E ← atLim? (← mkTy t (some (← freshKs (soft := true))))
    unless ← rule g r ((`f, .lam n t b .default) :: if E.isAppOf ``Ty.at then [(`A, E)] else []) do throwError "let"
  | .lit (.natVal _) => numeral g as e
  | .proj s i b => again (← mkProjection b (getStructureFields env s)[i]!)
  | _ =>
    let some c := e.getAppFn.constName? |
      let r ← mkConstWithFreshMVarLevels ``Cert.app
      if e.isApp then if ← rule g r (late := true) then return
      throwError "no rule for this term"
    if e.isAppOf ``OfNat.ofNat && (e.nat?.isSome || e.int?.isSome) then return ← numeral g as e
    if let some S := (← read).self then if c == S.fn then return ← selfCall g as e S
    if let some e' ← openBundle? e then return ← again e'
    let part := (env.getProjectionFnInfo? c).filter (!·.fromClass)
    -- a function with other constants than it has
    let E ← instantiateMVars as[7]!
    if E.isAppOfArity ``Ty.fn 8 then
      let (k, K') := (E.getAppArgs[3]!, E.getAppArgs[4]!)
      let known (k : Expr) : MetaM Bool := do if k.isMVar then k.mvarId!.isReadOnlyOrSyntheticOpaque else return true
      if (← known k) && (← known K') && (← whnfR (← inferType e)).isForall && !(isMatcherCore env c) then
        return ← if part.any fun p => e.getAppNumArgs > p.numParams then upcast g as e else again (← etaExpand e)
    -- a function that is a part of a record
    if part.any fun p => e.getAppNumArgs > p.numParams + 1 then
      if ← rule g (← mkConstWithFreshMVarLevels ``Cert.app) (late := true) then return
      throwError "a function in a record"
    if part.all (fun p => e.getAppNumArgs ≤ p.numParams) && (← whnfR (← inferType e)).isForall && !(isMatcherCore env c) then return ← again (← etaExpand e)
    if c == ``Bind.bind && e.getAppArgs[4]!.consumeMData.isConstOf ``Steps.tick then
      if ← rule g (← mkConstWithFreshMVarLevels ``Rule.tick) then return
    if c == ``Steps.ofPair then
      -- a function that counts its own steps has a program under the name `P.f`
      let x := e.appArg!.consumeMData.headBeta
      if let some f := x.getAppFn.constName? then
        let g := `RangeLIS.Machine.P ++ f
        if env.contains g then
          return ← again (mkAppN (mkConst g (x.getAppFn.constLevels!.map fun _ => levelZero)) x.getAppArgs)
        else if (← getConstInfo f) matches .ctorInfo _ then throwError "ofPair"
        else throwError "{f} counts its own steps and has no program"
    if isMatcherCore env c then
      return ← again ((← instantiateValueLevelParams (← getConstInfo c) e.getAppFn.constLevels!).beta e.getAppArgs)
    if c == ``DFunLike.coe && (e.getAppArgs[4]?.any fun f => f.isAppOf ``toLex || f.isAppOf ``ofLex) then
      return ← cert (← restate g as e.appArg!) as e.appArg!
    if (c == ``ite || c == ``dite) && e.getAppNumArgs > 5 then
      let (e', pf) ← choice e
      return ← byEq e' pf
    if let some (.recInfo _) := env.find? c then
      unless (← read).rules.contains (c.getPrefix ++ `casesOn) do missing.set (some c.getPrefix); throwError "no rule for {c}"
      let (e', pf) ← recToCases e
      let some pf := pf | return ← again e'
      return ← byEq e' pf
    if let some p := env.getProjectionFnInfo? c then
      if p.fromClass && !(← read).rules.contains c && c != ``Decidable.decide then
        let some e' ← withTransparency .all (unfoldProjInst? e) | throwError "which {c}?"
        return ← again e'
    unless (← read).rules.contains c do
      let T := match env.find? c with | some (.ctorInfo i) => some i.induct | _ => part.map (·.ctorName.getPrefix)
      if T.isSome then missing.set T; throwError "no rule for {c}"
    if let some k := keyOf e then
      let rs := (← read).rules.getD k #[]
      for r in rs do
        if ← rule g (← mkConstWithFreshMVarLevels r) then return
      if part.isSome then if ← recordOf (← instantiateMVars as[7]!) then return ← again (← recordEta e)
      unless rs.isEmpty do
        if c == ``Bind.bind then throwError "a step does not fit: {← rs.mapM fun r => do whyNot g (← mkConstWithFreshMVarLevels r)}"
        if (env.getProjectionFnInfo? c).any (·.fromClass) && c != ``Decidable.decide then
          if let some e' ← withTransparency .all (unfoldProjInst? e) then return ← again e'
        throwError "none of the rules {rs} fits"
    -- a function of an instance is not translated for itself
    if c == ``bne then if let some e' ← delta? e then return ← again e'
    if c == ``Decidable.decide then
      let some p ← unfoldDefinition? e.getAppArgs[0]! | throwError "no rule for the test {e.getAppArgs[0]!}"
      return ← again (mkApp2 e.getAppFn p.headBeta e.appArg!)
    let mine := `RangeLIS.Machine.C ++ c ++ `cert
    -- a function that is given a program (`stopS k m`) is opened: the program stays where it is
    unless (← getEnv).contains mine do if ← takesSteps c then if let some e' ← unfoldDefinition? e then return ← again e'
    unless (← getEnv).contains mine do
      if (← getReducibilityStatus c) matches .reducible then
        if let some e' ← unfoldDefinition? e then return ← again e'
      (← read).demand c
    if ← recordOf (← instantiateMVars as[7]!) then
      let t ← inferType e
      return ← again (← withLetDecl `r t e fun r => do mkLetFVars #[r] (← recordEta r))
    if ← rule g (← mkConstWithFreshMVarLevels mine) then return
    throwError "{c} does not give {← instantiateMVars as[7]!}"

/-- `e` is a function with other constants than are wanted: only the constants are compared. -/
partial def upcast (g : MVarId) (as : Array Expr) (e : Expr) : M Unit := do
  let E' ← mkFreshExprMVar (← inferType as[7]!)
  let g' ← mkFreshExprMVar (mkAppN (mkConst ``Cert) (as.set! 7 E'))
  cert g'.mvarId! (← instantiateMVars (← g'.mvarId!.getType)).getAppArgs e
  let some pf ← byName ``Cert.up [(`h, g'), (`l, ← lePf (← instantiateMVars E') (← instantiateMVars as[7]!))] (mkAppN (mkConst ``Cert) as) | throwError "up"
  g.assign pf

end

end RangeLIS.Machine.Tr
