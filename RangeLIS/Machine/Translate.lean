import RangeLIS.Machine.Args

/-!
# The command `translate`

`translate f` makes, for a definition `f` of the library, the program `C.f.code`, the constants `C.f.k` and `C.f.req`, and proves `C.f.cert`: the
program computes `f`, for every machine, every way to store the types that `f` leaves open, and all arguments.

A recursive `f` is handled through its unfolding equation, by induction on the budget: `f` pays a step before it calls itself, whatever the
recursion is on.
-/

set_option autoImplicit false

open Lean Meta Elab Command

namespace RangeLIS.Machine.Tr

/-- The number of instructions of a program, with the parts that have a name counted once. -/
partial def size (e : Expr) : Nat := match e with
  | .app f a => size f + size a
  | .const .. => 1
  | _ => 0

/-- The number of side conditions, and of those that are not about a recursive call, of the last definition. -/
initialize sidesOf : IO.Ref (Nat × Nat) ← IO.mkRef (0, 0)

/-- What a condition is about: `call` (the conditions of another definition), `num` (a number made from the arguments fits), `res` (one made from
results of calls), `lim` (a count or a budget is below the limit), or something else. -/
def kindOf (t : Expr) : String :=
  let b := t.getForallBody
  if b.getAppFn.isMVar then "self" else
  if b.getAppFn.constName?.any (fun n => n.getString! == "Safe") then "call" else
  if (b.find? (·.isConstOf ``Setting.fits)).isSome then if (t.find? (·.isConstOf ``Steps.val)).isSome then "res" else "num" else
  if (b.find? (·.isConstOf ``Setting.lim)).isSome then "lim" else
  match b.getAppFn.constName? with | some n => n.toString | none => "domain"

initialize kinds : IO.Ref (Array String) ← IO.mkRef #[]

/-- The arguments of a function of type `t`: variables; for a record with a type as a field its fields are the variables. -/
partial def arguments {α : Type} (t : Expr) (vars args : Array Expr) (k : Array Expr → Array Expr → Expr → MetaM α) : MetaM α := do
  let t' ← withReducible (whnf t)
  let .forallE n d b bi := t' | k vars args t
  let d := d.consumeMData
  let one := withLocalDecl n bi d fun x => arguments (b.instantiate1 x) (vars.push x) (args.push x) k
  let some T := d.getAppFn.constName? | one
  unless ← bundled T do return ← one
  let mk := getStructureCtor (← getEnv) T
  let rec fields (c : Expr) (i : Nat) (vars : Array Expr) : MetaM α := do
    match i, ← whnfR (← inferType c) with
    | i + 1, .forallE m d' _ _ =>
      withLocalDecl (n.eraseMacroScopes.appendAfter s!"_{m.eraseMacroScopes}") .default d' fun x => fields (mkApp c x) i (vars.push x)
    | _, _ => arguments (b.instantiate1 c) vars (args.push c) k
  fields (mkAppN (mkConst mk.name d.getAppFn.constLevels!) d.getAppArgs) mk.numFields vars

/-- Definitions with open domains in the result that `closeResult` closes (`half_domains f …`), or all (`half_domains_all`). For the others: `True` or `False`, see `translate`. The state of these references is not kept between files. -/
initialize halfNames : IO.Ref NameSet ← IO.mkRef {}
initialize halfAll : IO.Ref Bool ← IO.mkRef false

/-- The result is, or contains, an operation that is given functions, and the translation of another definition has left open where these are called. With `False` the operation could be given anything, but its own domain would be empty as soon as it calls the function. So: at all numbers of at most half a word (`CubeHalf.lean`), and everywhere for other types. -/
def closeResult (ret : Expr) : M Unit := do
  unless (← halfAll.get) || (← halfNames.get).contains (← read).fn do return
  let σ := (← read).σ; let mut open_ : Array MVarId := #[]
  for (D, _) in (← get).doms do for m in ← getMVars (← instantiateMVars D) do open_ := open_.push m
  for m in ← getMVars (← instantiateMVars ret) do
    unless open_.contains m do continue
    let τ ← instantiateMVars (← m.getType)
    unless isDom τ do continue
    m.assign (← halfDom σ τ)

mutual

partial def translate (f : Name) (freeze := false) (floats : Array (Name × Expr) := #[]) (fixes : Array (Name × Option Name) := #[]) : MetaM Unit := do
  let t0 ← IO.monoMsNow
  let mine := `RangeLIS.Machine.C ++ f
  if (← getEnv).contains (mine ++ `cert) then return
  let info ← getConstInfo f
  let F := mkConst f (info.levelParams.map fun _ => levelZero)
  if ← takesSteps f then throwError "{f} is given a program: it is opened where it is used"
  let rules ← readRules
  let tys ← readTys
  withLocalDecl `σ .implicit (mkConst ``Setting) fun σ => do
  withLocalDecl `whole .default (← mkEq (mkApp (mkConst ``Setting.W) σ) (mkApp (mkConst ``Setting.L) σ)) fun whole => do
  let room ← opaque_ (mkConst ``Nat)
  withLocalDecl `slow .default (mkApp2 (mkConst ``Setting.Slow) σ room) fun slow => do
  withLocalDecl `lK .implicit (mkConst ``Nat) fun lK => do
  withLocalDecl `gk .implicit (mkConst ``Nat) fun gk => do
  withLocalDecl `gK .implicit (mkConst ``Nat) fun gK => do
  withLocalDecl `jk .implicit (mkConst ``Nat) fun jk => do
  withLocalDecl `r_fk .implicit (mkConst ``Nat) fun rk => do
  withLocalDecl `r_fK .implicit (mkConst ``Nat) fun rK => do
  (fun k => do arguments (← inferType F) #[] #[] k) fun xs args res => do
  let c : Ctx := { fn := f, fixes, rules, tys, σ, lK, g := some (gk, gK), h := some jk, demand := fun g => withoutModifyingMCtx <| withLCtx {} {} do
    if (← failed.get).contains g then throwError "{g} was not translated"
    tryCatchRuntimeEx (twice g) fun ex => do
      if (← missing.get).isNone then failed.modify (·.insert g)
      if ex.isRuntime then throw ex else throwError "{g}: {ex.toMessageData}" }
  let usesL (e : Expr) := e.containsFVar lK.fvarId!
  withArgs c xs.toList {} fun a => do
  let (retT, _) ← ((mkTy res).run { c with tyVars := a.tyVars }).run {}
  let later := usesL retT || a.comp.any fun p => usesL p.2
  let uses (a : Args) (ks : Array Expr) := #[retT] ++ a.comp.map (·.2) |>.any fun E => ks.any fun k => E.containsFVar k.fvarId!
  let usesG := uses a #[gk, gK, jk]
  (fun k => if freeze || later || usesG then withArgs { c with frozen := true } xs.toList {} k else k a) fun a => do
  let usesG := uses a #[gk, gK, jk]
  let usesH := uses a #[jk]
  let c := { c with g := if usesG then c.g else none, h := if usesH then c.h else none, later }
  -- a new state has constants that may be chosen larger; a changed one has those that it had
  let keeps := (← keepers.get).contains f
  let (newT, _) ← ((mkTy res (some (rk, rK)) (state := true)).run { c with tyVars := a.tyVars }).run {}
  let mine? := keeps && a.ks.isEmpty && newT.containsFVar rk.fvarId!
  let retKs := if mine? then some (rk, rK) else if keeps && a.ks.size ≥ 2 then some (a.ks[a.ks.size - 2]!, a.ks.back!) else none
  let common := (if mine? then #[rk, rK] else #[]) ++ (if usesG then #[gk, gK] else #[]) ++ (if usesH then #[jk] else #[]) ++ (if later then #[lK] else #[])
  let ks' := a.ks ++ common
  let fx := mkAppN F args
  let mut given := none
  for q in ← labelled `cert_eqn do
    if (← forallTelescope (← getConstInfo q).type fun _ b => return b.eq?.bind fun t => t.2.1.getAppFn.constName?) == some f then given := some q
  if given.isNone then given := ← getUnfoldEqnFor? f (nonRec := true)
  let some q := given | throwError "{f} has no equation"
  -- the type of `f` may be an abbreviation for a type of functions
  let arity ← forallTelescope (← getConstInfo q).type fun ys _ => return min ys.size args.size
  let eq ← (args.extract arity args.size).foldlM (fun e x => mkCongrFun e x) (mkAppN (mkConst q F.constLevels!) (args.extract 0 arity))
  let some (_, _, body) := (← inferType eq).eq? | throwError "{f}: {← inferType eq}"
  let body := body.headBeta
  let isRec := body.find? (·.isConstOf f) |>.isSome
  let (tup, T) ← tuple a.comp.toList
  let nat := mkConst ``Nat; let v := mkConst ``V
  -- a number that the type of another argument speaks of stays the same in recursive calls
  let types ← (← xs.filterM fun x => return !(← isProof x)).mapM (inferType ·)
  let types := types ++ (← a.doms.mapM (inferType ·)) ++ floats.map fun d => d.2.beta (#[σ] ++ xs ++ a.doms)
  let vary := xs.filter fun x => !a.fixed.contains x && !(types.any (·.containsFVar x.fvarId!))
  -- the programs and the constants do not depend on the arguments that are computed
  let small := (vary.foldl (fun l x => l.erase x.fvarId!) (← getLCtx), ← getLocalInstances)
  let pfun ← do let t ← mkForallFVars vary (mkSort .zero); withLCtx small.1 small.2 (opaque_ t)
  let c := { c with tyVars := a.tyVars, small, args := #[σ] ++ xs ++ a.doms }
  let (code, k, ks, cb) ← withLCtx small.1 small.2 do return (← opaque_ v, ← mkFreshExprMVar nat, ← opaque_ nat, ← mkFreshExprMVar v)
  withLocalDecl `K .implicit nat fun K => do
  withBounds small (K :: common.toList ++ a.groups.toList) fun bounds => do
  let known (n u : Expr) : MetaM Expr := mkAppM ``Ty.R #[T, n, tup, u]
  let rec withFloats (i : Nat) (vars : Array (Name × Expr)) (k : Array (Name × Expr) → MetaM Unit) : MetaM Unit := do
    if h : i < floats.size then
      withLocalDecl ((`dom).appendIndexAfter i) .implicit (floats[i].2.beta c.args) fun x => withFloats (i + 1) (vars.push (floats[i].1, x)) k
    else k vars
  withFloats 0 #[] fun floats => do
  -- the type of the result; its domains are found; they may depend on the arguments, except in a recursion
  let now ← getLCtx
  let (ret, (st : Open)) ← withLCtx (if isRec then vary.foldl (fun l x => l.erase x.fvarId!) now else now) small.2 do
    ((do mkTy res (some (← retKs.getDM (freshKs true))) (state := keeps)).run { c with tyVars := a.tyVars }).run {}
  let R ← withLCtx small.1 small.2 (opaque_ nat)
  withLocalDecl `wide .default (mkApp2 (mkConst ``Setting.Room) σ R) fun wide => do
  let c := { c with args₀ := c.args, floats, room := some (wide, R) }
  let st := { st with fresh := st.fresh.push R }
  let floats := floats.map (·.2)
  let free := a.doms ++ floats
  -- `find body`: its proof; all constants are found
  let safe ← IO.mkRef false
  let find (self : Option Self) (hs ret goal : Expr) (st : Open) : MetaM Expr := do
    let pf ← mkFreshExprMVar goal
    let base := (← getLCtx, ← getLocalInstances)
    let g ← intoArgs pf.mvarId! a.comp.size
    let (_, st) ← ((do solve g; flush; closeResult ret).run { c with self, base, top := base.1, delay := true }).run st
    kinds.set (← st.sides.mapM fun h => do return kindOf (← instantiateMVars (← h.getType)))
    sidesOf.set (st.sides.size, (← st.sides.filterM fun h => do return !(← instantiateMVars (← h.getType)).getForallBody.getAppFn.isMVar).size)
    safe.set (← settleSafe (mine ++ `Safe) (#[σ] ++ xs ++ free) vary pfun hs st.sides)
    -- domains that nobody asked for
    for (D, neg) in st.doms do
      unless ← D.mvarId!.isAssigned do D.mvarId!.assign (← forallTelescope (← inferType D) fun ys _ => mkLambdaFVars ys (mkConst (if neg then ``False else ``True)))
    if isRec then ks.mvarId!.assign (← mkAppM ``HAdd.hAdd #[k, mkNatLit 1])
    let names ← IO.mkRef 0
    let named (x s : Expr) : MetaM Expr := do
      if x == R then return ← addConst (mine ++ `room) ks' s
      if ret.find? (· == x) |>.isNone then return s
      let n := mine ++ (`o).appendIndexAfter (← names.get)
      names.modify (· + 1)
      addConst n ks' s
    settleAll named st slow room.mvarId! bounds.toArray
    instantiateMVars pf
  -- `main n : ∀ vary u, known → Cert …`
  let main ← withLocalDeclD `n nat fun n => withLocalDeclD `hs (mkAppN pfun vary) fun hs => withLocalDeclD `u v fun u => do withLocalDeclD `hu (← known n u) fun hu => do
    let certE (ρ e c k : Expr) : Expr := mkAppN (mkConst ``Cert) #[σ, n, K, ρ, res, e, c, ret, k]
    if isRec then
      let P (s c k : Expr) : MetaM Expr := do mkLambdaFVars #[n] (← mkForallFVars (vary ++ #[hs, u, hu]) (certE (mkApp2 (mkConst ``V.pair) s u) fx c k))
      withLocalDeclD `s v fun s => do
      let hyp (Q : Expr) : MetaM Expr := withLocalDeclD `m nat fun m => do withLocalDeclD `hm (← mkAppM ``LT.lt #[m, n]) fun hm => do
        mkForallFVars #[m, hm] (mkApp Q m).headBeta
      withLocalDeclD `self (← hyp (← P s (mkConst ``call) ks)) fun self => do
        let pf ← find (some ⟨f, self, n, s⟩) hs ret (← mkForallFVars #[u, hu] (certE (mkApp2 (mkConst ``V.pair) s u) body cb k)) st
        let clo := mkApp2 (mkConst ``V.pair) cb (mkApp (mkConst ``V.int) (toExpr (0 : Int)))
        code.mvarId!.assign (← mkAppM ``seq #[← mkAppM ``both #[← mkAppM ``quote #[clo], mkConst ``ident], mkConst ``call])
        withLocalDeclD `ih (← hyp (← P clo cb k)) fun ih => do
          let self' ← withLocalDeclD `m nat fun m => do withLocalDeclD `hm (← mkAppM ``LT.lt #[m, n]) fun hm => do
            withLocalDeclD `u v fun u => do withLocalDeclD `hu (← known m u) fun hu => do
              mkLambdaFVars (#[m, hm] ++ vary ++ #[hs, u, hu]) (← mkAppM ``Cert.loop #[← rflOf clo, mkAppN ih (#[m, hm] ++ vary ++ #[hs, u, hu])])
          let step ← mkLambdaFVars (vary ++ #[hs, u, hu]) (← mkAppM ``Cert.eq #[eq, mkApp2 pf u hu])
          let step ← mkLambdaFVars #[n, ih] ((← instantiateMVars step).replaceFVars #[s, self] #[clo, self'])
          let ind ← mkAppOptM ``Nat.strongRecOn #[← P clo cb k, n, step]
          mkLambdaFVars (#[n] ++ vary ++ #[hs, u, hu]) (← mkAppM ``Cert.start #[← mkAppM ``Cert.loop #[← rflOf clo, mkAppN ind (vary ++ #[hs, u, hu])]])
    else do
      let pf ← find none hs ret (← mkForallFVars #[u, hu] (certE u body cb k)) st
      code.mvarId!.assign cb
      mkLambdaFVars (#[n] ++ vary ++ #[hs, u, hu]) (← mkAppM ``Cert.eq #[eq, mkApp2 pf u hu])
  let main ← instantiateMVars main
  let kAll ← if isRec then mkAppM ``HAdd.hAdd #[k, mkNatLit 8] else pure k
  let t1 ← IO.monoMsNow
  -- the program knows the constant of the work that it defers
  let codeV ← instantiateMVars code
  let lks := ks'.filter fun x => codeV.containsFVar x.fvarId!
  addDef (mine ++ `code) (← mkLambdaFVars lks codeV)
  let kc ← addConst (mine ++ `k) ks' (← natOf kAll)
  let mut names := #[]
  for (_, r, _) in bounds, i in [0:bounds.length] do
    let n := if i == 0 then mine ++ `req else mine ++ (`req).appendIndexAfter i
    names := names.push (← addConst n ks' (mkMVar r))
  let rec withReqs (l : List ((Expr × MVarId × Expr) × Expr)) (acc : Array Expr) (k : Array Expr → MetaM (Expr × Expr)) : MetaM (Expr × Expr) := match l with
    | [] => k acc
    | ((x, _, _), n) :: l => do
      withLocalDeclD `hK (← mkAppM ``LE.le #[n, x]) fun h => withReqs l (acc.push h) k
  -- the theorem in the form of a rule
  withLocalDecl `n .implicit nat fun n => do
  withLocalDecl `ρ .implicit v fun ρ => do
  let rec go (i : Nat) (acc : Array Expr) (hs : List (Expr × Expr)) : MetaM (Expr × Expr) := do
    if h : i < a.comp.size then
      let (x, E) := a.comp[i]
      withLocalDecl ((`c).appendIndexAfter i) .implicit v fun ci => do
      withLocalDecl ((`κ).appendIndexAfter i) .implicit nat fun ki => do
      withLocalDeclD ((`h).appendIndexAfter i) (mkAppN (mkConst ``Cert) #[σ, n, K, ρ, (← inferType E).appArg!, x, ci, E, ki]) fun hi => do
        go (i+1) (acc ++ #[ci, ki, hi]) (hs ++ [(x, hi)])
    else
      withReqs (bounds.zip names.toList) #[] fun hR => do
      let isSafe ← safe.get
      withLocalDeclD `safe (if isSafe then mkAppN (mkConst (mine ++ `Safe)) (#[σ] ++ xs ++ free) else mkConst ``True) fun hSafe => do
      let ps := if isSafe then #[hSafe] else #[]
      let tc ← tupleCert σ n K ρ hs
      let pf ← mkAppM ``Cert.withArg #[tc, mkAppN main (#[n] ++ vary ++ #[if isSafe then hSafe else mkConst ``True.intro])]
      let some as := certOf (← instantiateMVars (← inferType pf)) | throwError "final"
      let ct := as[6]!.getAppArgs[0]!
      let kt := as[8]!.appFn!.appArg!.appFn!.appArg!
      let concl := mkAppN (mkConst ``Cert) ((as.set! 6 (← mkAppM ``seq #[ct, mkAppN (mkConst (mine ++ `code)) lks])).set! 8
        (← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[kt, kc], mkNatLit 2]))
      let pf ← instantiateMVars (pf.replaceFVars (bounds.toArray.map (·.2.2)) hR)
      let used := fun h : Expr => pf.containsFVar h.fvarId!
      let vars := #[σ] ++ #[whole, slow].filter used ++ xs ++ a.extra ++ floats ++ common ++ #[wide].filter used ++ #[K, n, ρ] ++ acc ++ hR ++ ps
      return (← instantiateMVars (← mkForallFVars vars concl), ← instantiateMVars (← mkLambdaFVars vars pf))
  let (type, value) ← go 0 #[] []
  let t2 ← IO.monoMsNow
  if type.hasFVar || value.hasFVar then
    throwError "{(collectFVars (collectFVars {} type) value).fvarIds.map mkFVar} is left in the certificate of {f}"
  addDecl (.thmDecl { name := mine ++ `cert, levelParams := [], type, value })
  let t3 ← IO.monoMsNow
  let lines := (← findDeclarationRanges? f).map fun r => r.range.endPos.line - r.range.pos.line + 1
  let size := size (← instantiateMVars code)
  let (sides, own) ← sidesOf.get
  stats.modify (·.push s!"{f}\t{lines.getD 0}\t{size}\t{t2 - t0}\t{sides}\t{own}\t{" ".intercalate (← kinds.get).toList}")
  logInfo m!"{f}: {lines.getD 0} lines, {size} instructions, {sides} side conditions, {t2 - t0} ms to find, {t3 - t2} ms to check"

/-- If it fails: once more with the functions among the arguments known for the largest budget; closures that are kept need this. Also once more
for each domain that is not determined, or that is not the one that is needed. -/
partial def twice (g : Name) (freeze := false) (floats : Array (Name × Expr) := #[]) (fixes : Array (Name × Option Name) := #[]) : MetaM Unit := do
  let s ← saveState
  let back : MetaM Unit := do s.restore; if let some e ← goodEnv.get then setEnv e
  goodEnv.set (some (← getEnv))
  needFloat.set none
  needFix.set #[]
  try translate g freeze floats fixes; goodEnv.set (some (← getEnv)) catch ex =>
    if ex.isRuntime || (← missing.get).isSome then throw ex
    if let some τ ← needFloat.get then
      if floats.size ≥ 40 then throwError "too many domains: {ex.toMessageData}"
      back
      return ← twice g freeze (floats.push τ) fixes
    let more ← needFix.get
    if !more.isEmpty && !more.any fun x => fixes.any (·.1 == x.1) then
      back
      return ← twice g freeze floats (fixes ++ more)
    if freeze || ((← ex.toMessageData.toString).splitOn "with the budget").length < 2 then throw ex
    back
    twice g true floats fixes

end

/-- `high_field T.x …` -/
elab "high_field " xs:ident+ : command => for x in xs do highFields.modify (·.insert x.getId)

/-- `keeps_functions f …` -/
elab "keeps_functions " xs:ident+ : command => for x in xs do keepers.modify (·.insert (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo x))

/-- `half_domains f …`: the functions that the results of `f …` keep or are given are called at numbers of at most half a word (`CubeHalf.lean`). -/
elab "half_domains " xs:ident+ : command => for x in xs do halfNames.modify (·.insert (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo x))

/-- The same for every definition that is translated after it in this file. -/
elab "half_domains_all" : command => halfAll.set true

/-- `own_group f.x …` -/
elab "own_group " xs:ident+ : command => for x in xs do ownGroup.modify (·.insert x.getId)

elab "translate " fs:ident+ : command => liftTermElabM <| withOptions options do
  for f in fs do twice (← realizeGlobalConstNoOverloadWithInfo f)

end RangeLIS.Machine.Tr
