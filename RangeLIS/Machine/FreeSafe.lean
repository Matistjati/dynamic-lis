import RangeLIS.Machine.HandPass

/-!
# `Safe` where every number fits

`free_safe f …` proves, for a translated function `f`: **in a setting where every integer fits, the condition `Safe` of `f` holds for all arguments** (`C.f.free`), if the functions that `f` is given may be called
everywhere. No hypothesis on sizes is left, so this shows that `Safe` of `f` asks for nothing but sizes. The functions that `f` calls are done first.

It is for proofs about jobs that are stopped before their end, whose numbers are not known to fit. The two programs of this folder do not need it.
**Products:** a function that makes a product of depth `B` needs `2 ^ B` in the time of a constant number of steps (`Hand.pow2Rule`), and this is no question of size alone. For such a function:
`free_safe_tiny B in f …`, with the hypothesis `Tiny σ (2 ^ B)`.

**Not said:** such a setting is no machine. For a machine see `BlocksSafe*.lean`.

If a condition is something else than a size, `P σ …` say, the command looks for a theorem `P.free` with the conclusion `σ.Free → P σ …`, and gives an error if there is none.
-/

set_option autoImplicit false

open Lean Meta Elab Command

namespace RangeLIS.Machine

/-- Every integer fits. -/
def Setting.Free (σ : Setting) : Prop := ∀ y : ℤ, σ.fits y = true

theorem Hand.Tiny.zero_left {σ : Setting} {a : ℕ} (h : Hand.Tiny σ a) : Hand.Tiny σ (0 + a) := by rwa [Nat.zero_add]

namespace Tr

def freeName (f : Name) : Name := f ++ `free

mutual

/-- Prove `g`. `free : σ.Free`; `doms`: domains that are true everywhere, with their proofs. -/
partial def freeGoal (free : Expr) (doms : Array (Expr × Expr)) (g : MVarId) : MetaM Unit := do
  let (_, g) ← g.intros
  g.withContext do
  let t := (← instantiateMVars (← g.getType)).headBeta
  let g ← g.change t
  if t.isForall then return ← freeGoal free doms g
  if t.isConstOf ``True then g.assign (mkConst ``trivial); return
  if t.isAppOfArity ``And 2 then
    for h in ← g.apply (mkConst ``And.intro) do freeGoal free doms h
    return
  if t.isAppOfArity ``Setting.Half 2 then g.assign (← mkAppOptM ``Or.inr #[← mkAppM ``LE.le #[← mkAppM ``Int.natAbs #[t.appArg!], ← halfOf free], none, free]); return
  if let some (_, a, b) := t.eq? then
    if a.isAppOf ``Setting.fits && b.isConstOf ``Bool.true then g.assign (mkApp free a.appArg!); return
  if t.isAppOfArity ``Hand.Tiny 2 then
    if t.appArg!.isAppOf ``HAdd.hAdd then for h in ← g.apply (mkConst ``Hand.Tiny.zero_left) do h.assumption
    else g.assumption
    return
  let f := t.getAppFn
  if let some (_, h) := doms.find? (·.1 == f) then g.assign (mkAppN h t.getAppArgs); return
  if let .const n _ := f then
    if n.getString! == "Safe" && (`RangeLIS.Machine.C).isPrefixOf n then
      freeFor n.getPrefix
      for h in ← g.apply (← mkAppOptM (freeName n.getPrefix) #[none, some free]) do freeGoal free doms h
      return
    if (← getEnv).contains (n ++ `free) then
      for h in ← g.apply (← mkAppOptM (n ++ `free) ((t.getAppArgs.map some).push (some free))) do freeGoal free doms h
      return
  throwError "not a size: {t}"
where
  halfOf (free : Expr) : MetaM Expr := do
    let σ := (← inferType free).appArg!
    mkAppM ``HPow.hPow #[mkNatLit 2, ← mkAppM ``HDiv.hDiv #[← mkAppM ``Setting.L #[σ], mkNatLit 2]]

/-- `C.f.free` for `m = C.f`; `tiny`: the name of an argument `B` for which `Tiny σ (2 ^ B)` is assumed. -/
partial def freeFor (m : Name) (tiny : Option Name := none) : MetaM Unit := do
  if (← getEnv).contains (freeName m) then return
  let some info := (← getEnv).find? (m ++ `Safe) | throwError "{m} has no condition"
  let some val := info.value? | throwError "{m}.Safe is closed"
  let (thm, prf) ← withLCtx {} {} do lambdaTelescope val fun xs body => do
    let σ := xs[0]!
    withLocalDeclD `free (mkApp (mkConst ``Setting.Free) σ) fun free => do
    let isGiven (x : Expr) : MetaM Bool := do
      let t ← inferType x
      return t.isForall && t.getForallBody.isProp && (((← x.fvarId!.getUserName).eraseMacroScopes.toString.splitOn "_dom").length > 1)
    let given ← (xs.extract 1 xs.size).filterM isGiven
    let hyps : Array (Name × (Array Expr → MetaM Expr)) := given.map fun D => (`h, fun _ => do forallTelescope (← inferType D) fun ys _ => mkForallFVars ys (mkAppN D ys))
    let B? ← xs.findM? fun x => return some (← x.fvarId!.getUserName).eraseMacroScopes == tiny
    if tiny.isSome && B?.isNone then throwError "{m} has no such argument"
    let two (B : Expr) : MetaM Expr := do mkAppM ``Hand.Tiny #[σ, ← mkAppM ``HPow.hPow #[mkNatLit 2, B]]
    let hyps := match B? with
      | some B => hyps.push (`tiny, fun _ => two B)
      | none => hyps
    withLocalDeclsD hyps fun hs => do
      let goal := mkAppN (mkConst info.name (info.levelParams.map mkLevelParam)) xs
      let g ← mkFreshExprSyntheticOpaqueMVar body
      let doms := given.zip hs
      if body.isAppOfArity ``Exists 2 then
        let P := body.appFn!.appArg!
        -- the argument `B` of a recursive function: where it stands in `Pre x y …`
        let start := (body.appArg!.bindingBody!.appFn!.appArg!).getAppArgs
        let Pre ← forallTelescope P fun ys _ => do
          let Q ← match B? with
            | some B => match start.findIdx? (· == B) with
              | some i => two ys[i]!
              | none => pure (mkConst ``True)
            | none => pure (mkConst ``True)
          mkLambdaFVars ys Q
        let h ← mkFreshExprSyntheticOpaqueMVar (body.appArg!.beta #[Pre])
        freeGoal free doms h.mvarId!
        g.mvarId!.assign (← mkAppOptM ``Exists.intro #[P, body.appArg!, Pre, h])
      else freeGoal free doms g.mvarId!
      let all := #[σ, free] ++ xs.extract 1 xs.size ++ hs
      let pf ← mkLambdaFVars all (← mkExpectedTypeHint (← instantiateMVars g) goal)
      return (← mkForallFVars all goal, pf)
  addDecl (.thmDecl { name := freeName m, levelParams := info.levelParams, type := ← instantiateMVars thm, value := ← instantiateMVars prf })

end

end Tr

/-- `free_safe_tiny B in f …`: with the hypothesis `Tiny σ (2 ^ B)` for the argument `B`. -/
elab "free_safe_tiny " B:ident " in " xs:ident+ : command => liftTermElabM do
  for x in xs do
    let f ← realizeGlobalConstNoOverloadWithInfo x
    try Tr.freeFor (`RangeLIS.Machine.C ++ f) (some B.getId) catch e => logErrorAt x m!"{f}: {e.toMessageData}"

/-- `free_safe f …` -/
elab "free_safe " xs:ident+ : command => liftTermElabM do
  for x in xs do
    let f ← realizeGlobalConstNoOverloadWithInfo x
    unless (← getEnv).contains (`RangeLIS.Machine.C ++ f ++ `Safe) do continue
    try Tr.freeFor (`RangeLIS.Machine.C ++ f) catch e => logErrorAt x m!"{f}: {e.toMessageData}"

end RangeLIS.Machine
