import RangeLIS.Machine.TacBase
import RangeLIS.Machine.CubeHalf

/-! # The translator: how types are stored, domains of functions, the environment -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace RangeLIS.Machine.Tr

/-- `… → Prop`: the domain of a function. -/
def isDom (t : Expr) : Bool := t.isForall && t.getForallBody.isProp

/-- A new domain of type `t`; for a function with the arguments `own`, `t` is `Prop`. It may depend on all arguments under which it stands; but
those of functions that an operation is given do not depend on its other arguments: such functions may be kept in a state. -/
def newDom (t : Expr) (neg : Bool) (own : Array Expr := #[]) : M Expr := do
  let c ← read
  let (l, i, ys) := c.under.getD (← getLCtx, ← getLocalInstances, #[])
  let ys := if neg || c.kept then own else ys
  let l := if c.kept && !c.top.isEmpty then c.top else l
  let t ← mkForallFVars ys t
  let D ← withLCtx l i (mkFreshExprMVar t)
  modify fun s => { s with doms := s.doms.push (D, neg) }
  return mkAppN D ys

/-- `k xs` with variables `xs` for the arguments of a function; what is made there may depend on them. `A x` is made for each argument on the way. -/
def underArgs {α : Type} (as : List Expr) (A : Expr → M Expr) (k : List (Expr × Expr) → M α) (xs : List (Expr × Expr) := []) : M α := do
  let (l, i, ys) ← match (← read).under with
    | some u => pure u
    | none => pure (xs.foldl (fun l x => l.erase x.1.fvarId!) (← getLCtx), ← getLocalInstances, #[])
  let under {γ : Type} (m : M γ) : M γ := if xs.isEmpty then m else withReader (fun c => { c with under := some (l, i, ys ++ (xs.map (·.1)).toArray) }) m
  match as with
  | a :: as => do
    let E ← under (A a)
    withLocalDeclD `a a fun x => underArgs as A k (xs ++ [(x, E)])
  | [] => under (k xs)

/-- `Ty.fn` for the arguments `x` stored as `A`; the domain `d` of the last speaks of all. -/
def fnTy (σ k K d C : Expr) : List (Expr × Expr) → MetaM Expr
  | [] => return C
  | (x, A) :: As => do
    let d' ← mkLambdaFVars #[x] (if As.isEmpty then d else mkConst ``True)
    mkAppM ``Ty.fn #[σ, k, K, A, d', ← mkLambdaFVars #[x] (← fnTy σ k K d C As)]

/-- `a₁ → … → r` as `[a₁, …]` and `r`. -/
partial def arrows (t : Expr) : MetaM (List Expr × Expr) := do
  match t.consumeMData.headBeta with
  | .forallE _ a b _ =>
    if b.hasLooseBVars then throwError "a dependent function {t}"
    let (as, r) ← arrows b
    return (a :: as, r)
  | t => return ([], t)

/-- The same `Ty`, where the type in each part is written as the part itself says: instances do not look through names of types. -/
partial def tidy (E : Expr) : MetaM Expr := do
  let E ← instantiateMVars E
  unless E.isApp && E.getAppFn.isConst do return E
  let as ← E.getAppArgs.mapM fun a => do if (← whnfR (← inferType a)).isAppOf ``Ty then tidy a else return a
  let ts ← as.filterMapM fun a => do let t ← whnfR (← inferType a); return if t.isAppOf ``Ty then some t.appArg! else none
  if ts.isEmpty then return E
  let pi ← getFunInfo E.getAppFn
  let mut os := #[]
  for a in as, i in [0:as.size] do
    let implicit := pi.paramInfo[i]?.any (·.isImplicit)
    os := os.push (if implicit && (← inferType a).isSort then none else some a)
  try mkAppOptM' E.getAppFn os catch _ => return E

/-- Can `E` be `Flat`, if the type variables are? -/
def isFlat (E : Expr) : List Expr → MetaM Bool
  | [] => return (← synthInstance? (← mkAppM ``Flat #[← tidy E])).isSome
  | V :: Vs => do
    if V.isFVar then withLocalDecl `flat .instImplicit (← mkAppM ``Flat #[V]) fun _ => isFlat E Vs else isFlat E Vs

/-- What contains functions that count steps is known for the largest budget when it is given to a function or kept in a state. -/
def atLim? (E : Expr) : M Expr := do
  if ← isFlat E ((← read).tyVars.map (·.2)).toList then return E
  mkAppM ``Ty.at #[E, mkApp (mkConst ``Setting.lim) (← read).σ]

/-- A record that has a type as a field (`State`): it is taken apart, its fields are arguments of their own. -/
def bundled (T : Name) : MetaM Bool := do
  let env ← getEnv
  unless isStructure env T do return false
  forallTelescope (← getConstInfo (getStructureCtor env T).name).type fun xs _ => do
    (xs.extract (getStructureCtor env T).numParams xs.size).anyM fun x => do return (← whnfR (← inferType x)).isSort && !(← isProp x)

/-- `O.field …` for a record `O` of this kind. -/
def openBundle? (e : Expr) : MetaM (Option Expr) := do
  let some c := e.getAppFn.constName? | return none
  let some p := (← getEnv).getProjectionFnInfo? c | return none
  if e.getAppNumArgs ≤ p.numParams then return none
  unless ← bundled p.ctorName.getPrefix do return none
  let s ← whnfD e.getAppArgs[p.numParams]!
  unless s.isAppOf p.ctorName do return none
  return some ((s.getAppArgs[p.numParams + p.i]!).beta (e.getAppArgs.extract (p.numParams + 1) e.getAppNumArgs))

/-- The standard way in which a type is stored. `state`: it is a part of a state on which a record operates; what contains functions is known there for
the largest budget, as deep inside as possible. `direct`: it is a function that is an argument of a definition; then what it is given has the constants
`jk gK`. -/
partial def mkTy (t : Expr) (ks : Option (Expr × Expr) := none) (state := false) (direct := false) (neg := false) : M Expr := do
  let t := (← instantiateMVars t).consumeMData.headBeta
  if let some (_, E) := (← read).tyVars.find? (·.1 == t) then return E
  if t.isForall then
    let (as, r) ← arrows t
    let ks ← match ks with | some k => pure k | none => freshKs
    let deep ← if direct then pure true else pure (ks.1 == (← constsG).1 || (← read).h == some ks.1 || (← get).h == some ks.1)
    let inner ← if deep then constsH else constsG
    return ← underArgs as (fun a => do atLim? (← mkTy a inner (neg := !neg))) fun xs => do
      let d ← newDom (mkSort .zero) neg (xs.map (·.1)).toArray
      fnTy (← read).σ ks.1 ks.2 d (← mkTy r ks (state && r.isAppOf ``Steps) direct neg) xs
  if let some t ← openBundle? t then return ← mkTy t ks state direct neg
  let some c := t.getAppFn.constName? | throwError "how is {t} stored?"
  if let some r := (← read).tys[c]? then
    let r ← mkConstWithFreshMVarLevels r
    let (xs, _, b) ← forallMetaTelescope (← inferType r)
    unless ← isDefEq b.appArg! t do throwError "how is {t} stored? ({b})"
    let mut ks := ks
    -- a state that contains functions, as a parameter of a record of operations: they are functions that were given to an operation
    let own ← xs.anyM fun x => return (← x.mvarId!.getDecl).userName == `fk
    for x in xs do
      let tx ← instantiateMVars (← inferType x)
      if tx.isConstOf ``Setting then x.mvarId!.assign (← read).σ
      else if tx.isAppOf ``Ty then
        let inner ← if own then do pure (some (← constsG)) else pure ks
        let E ← withReader (fun c => { c with kept := c.kept || own || state }) do mkTy tx.appArg! inner (own || state) (neg := neg)
        x.mvarId!.assign (← if own || state then atLim? E else pure E)
      else unless ← x.mvarId!.isAssigned do
        let n := (← x.mvarId!.getDecl).userName
        if isDom tx then x.mvarId!.assign (← withReader (fun c => { c with kept := c.kept || state }) do newDom tx (neg != n.toString.startsWith "ndom")); continue
        if n == `lK then x.mvarId!.assign (← constL); continue
        if let some k := ← shared n then x.mvarId!.assign k; continue
        unless n == `fk || n == `fK do throwError "how is {t} stored? The argument {x} : {tx} is not known"
        if ks.isNone then ks := some (← freshKs (soft := state))
        let some k := ks | unreachable!
        x.mvarId!.assign (if n == `fk then k.1 else k.2)
    return ← instantiateMVars (mkAppN r xs)
  let some t' ← unfoldDefinition? t | do
    if (← getConstInfo c) matches .inductInfo _ then missing.set (some c)
    throwError "how is {t} stored?"
  mkTy t' ks state direct neg

/-- The domain of type `τ` that says: the numbers among the arguments are at most half a word (`CubeHalf.lean`); nothing about arguments of other types. -/
def halfDom (σ τ : Expr) : MetaM Expr := forallTelescope τ fun xs _ => do
  let mut ps : List Expr := []
  for x in xs.reverse do
    let t ← whnfR (← inferType x)
    if t.isConstOf ``Int then ps := mkApp2 (mkConst ``Setting.Half) σ x :: ps
    else if t.isConstOf ``Nat then ps := mkApp2 (mkConst ``Setting.Half) σ (← mkAppOptM ``Nat.cast #[mkConst ``Int, none, x]) :: ps
  let mut Q := mkConst ``True
  if let last :: rest := ps.reverse then Q := rest.foldl (fun Q P => mkApp2 (mkConst ``And) P Q) last
  mkLambdaFVars xs Q

/-- In a list of fixes, in place of a variable: this domain is `halfDom`. -/
def halfMark : Name := `half_of_a_word

/-- An argument is stored as `A`, and `B` is needed: the domains in `A` that must be others. New constants in one of them become those in the other. -/
partial def clash (A B : Expr) : MetaM (Array (Name × Option Name)) := do
  let B ← instantiateMVars B
  if A != B && (A.isFVar || A.isMVar) && (B.isFVar || B.isMVar) && (← inferType A).isConstOf ``Nat then
    if B.isMVar then B.mvarId!.assign A else if A.isMVar then A.mvarId!.assign B
    return #[]
  if A.isFVar && A != B && isDom (← instantiateMVars (← inferType A)) then
    let me := (← A.fvarId!.getUserName).eraseMacroScopes
    if B.isFVar then
      let you := (← B.fvarId!.getUserName).eraseMacroScopes
      return #[if (← B.fvarId!.getDecl).index < (← A.fvarId!.getDecl).index then (me, some you) else (you, some me)]
    if B.getLambdaBody.isConstOf ``True then return #[(me, none)]
    if let some h := B.getLambdaBody.find? (·.isAppOfArity ``Setting.Half 2) then
      if ← withReducible (isDefEq B (← halfDom h.appFn!.appArg! (← instantiateMVars (← inferType A)))) then return #[(me, some halfMark)]
    return #[]
  unless A.isApp && B.isApp && A.getAppFn == B.getAppFn && A.getAppNumArgs == B.getAppNumArgs do return #[]
  let mut out := #[]
  for a in A.getAppArgs, b in B.getAppArgs do
    for x in ← clash a b do unless out.any (·.1 == x.1) do out := out.push x
  return out

/-- The way from `ρ` to its part `v`. -/
partial def pathTo (v ρ : Expr) : Option (List Bool) :=
  if ρ == v then some [] else
  if ρ.isAppOfArity ``V.pair 2 then
    match pathTo v ρ.appArg! with
    | some p => some (true :: p)
    | none => (pathTo v ρ.appFn!.appArg!).map (false :: ·)
  else none

/-- An instance, for the type as it is written in the `Ty`, which may be another name of the same type. -/
def instOf (t : Expr) : MetaM Expr := do
  let t ← instantiateMVars t
  synthInstance (← if t.isAppOf ``Free || t.isAppOf ``Flat then mkAppM t.getAppFn.constName! #[← tidy t.appArg!] else pure t)

/-- The theorem `c` with these arguments; its conclusion is unified with `target`; instances are found. -/
def byName (c : Name) (args : List (Name × Expr)) (target : Expr) : MetaM (Option Expr) := do
  let r ← mkConstWithFreshMVarLevels c
  let (xs, bis, b) ← forallMetaTelescope (← inferType r)
  let mut proofs := #[]
  for (s, v) in args do
    let some x ← xs.findM? fun x => do return (← x.mvarId!.getDecl).userName.eraseMacroScopes == s | throwError "{c} has no argument {s}"
    if ← isProp (← inferType x) then proofs := proofs.push (x, v) else unless ← isDefEq x v do return none
  unless ← isDefEq b target do throwError "{c}: {b}\n is not\n {target}"
  for (x, v) in proofs do unless ← isDefEq x v do throwError "{c}: {← inferType x}\n is not\n {← inferType v}"

  for (x, bi) in xs.zip bis do
    if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then x.mvarId!.assign (← instOf (← inferType x))
  return some (mkAppN r xs)

/-- After `m ≤ n` or `m < n` was introduced: everything known for the budget `n` holds for `m`. -/
def lower (g : MVarId) (h : FVarId) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← h.getType)
  let strict := t.isAppOf ``LT.lt
  let as := t.getAppArgs
  let (m, n) := (as[as.size-2]!, as[as.size-1]!)
  let le ← if strict then mkAppM ``le_of_lt #[mkFVar h] else pure (mkFVar h)
  let mut g := g
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let td ← instantiateMVars d.type
    if td.isAppOf ``Ty.R && td.getAppArgs[2]! == n then
      let p ← mkAppOptM ``Ty.mono #[none, td.getAppArgs[1]!, m, n, none, none, le, d.toExpr]
      g ← (← g.assert d.userName (← inferType p).headBeta p).intro1 <&> (·.2)
    if td.isAppOfArity ``LT.lt 4 && td.getAppArgs[2]! == n && d.fvarId != h then
      let p ← mkAppM ``lt_of_le_of_lt #[le, d.toExpr]
      g ← (← g.assert d.userName (← inferType p) p).intro1 <&> (·.2)
  return g

/-- After `N = σ.lim` was introduced: what holds for every budget holds for `N`. -/
def atLim (g : MVarId) (N : Expr) : MetaM MVarId := g.withContext do
  let mut g := g
  let mut seen : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let td ← instantiateMVars d.type
    if td.isAppOf ``Ty.R && td.getAppArgs[2]! != N then
      let E := td.getAppArgs[1]!
      -- the same is known for many budgets
      let key := (td.getAppArgs[3]!, td.getAppArgs[4]!)
      if seen.contains key then continue
      seen := seen.push key
      let some i ← synthInstance? (← mkAppM ``Flat #[E]) | continue
      let p ← mkAppOptM ``Flat.flat #[none, E, i, N, none, none, none, d.toExpr]
      g ← (← g.assert d.userName (← inferType p).headBeta p).intro1 <&> (·.2)
  return g

/-- Rewrite a goal with a term that is equal by definition. -/
def restate (g : MVarId) (as : Array Expr) (e : Expr) : MetaM MVarId :=
  g.replaceTargetDefEq (mkAppN (mkConst ``Cert) (as.set! 5 e))

end RangeLIS.Machine.Tr
