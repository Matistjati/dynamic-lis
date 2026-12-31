import RangeLIS.Machine.BelowLayers
import RangeLIS.Machine.BelowAbove

/-!
# If all numbers fit, the conditions of the three jobs hold

`eOpn.Safe.free`, `ePush.Safe.free`, `eAsk.Safe.free`: in a setting without a largest number, and with fewer counted steps than a word has bits (`Free'`), the conditions `Safe` of a new epoch, of a phase and of a query hold for ALL arguments. So they contain nothing but "this number fits", and "`2 ^ B` is small" for numbers `B` that have been counted (`Paid`).
**No machine is such a setting**: there is a largest number, and `lim` is much more than `L`. `Free'` holds only in the artificial setting `big` (`BelowAbove.lean`). So this says nothing about `Safe` on a machine.
`BelowStop.lean` uses this for a job that is stopped; there it is what makes a condition on the cost of the job unnecessary.

The command `free_lemmas` proves it for every predicate that they mention, in the order in which they use each other.
-/

open Lean Meta Elab Command

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

namespace RangeLIS.Machine.BelowFree

theorem fits_free (σ : Setting) (h : Free' σ) (z : ℤ) : σ.fits z = true := h.1 z
theorem half_free (σ : Setting) (h : Free' σ) (z : ℤ) : σ.Half z := Or.inr h.1
theorem small_free (σ : Setting) (a : ℕ) (h : Free' σ) : Hand.Small σ a := Or.inr h.1
theorem paid_tiny (σ : Setting) (B : ℕ) (h : Free' σ) (p : Paid σ B) : Hand.Tiny σ (2 ^ B) := p.tiny h.2
theorem tiny_add (σ : Setting) (B : ℕ) (h : Hand.Tiny σ (2 ^ B)) : Hand.Tiny σ (0 + 2 ^ B) := by rwa [Nat.zero_add]

/-- The functions with a depth `B` among the arguments. Their lemmas have the hypothesis that `2 ^ B` is small. -/
def deep : List Name := [`glue, `stat, `kerB, `buildT].map fun f => `RangeLIS.Machine.C.DynLIS.CubeBlock.K6 ++ f ++ `Safe

/-- `2 ^ B` is small, for the last natural number `B` among `xs`. -/
def depthOf (σ : Expr) (xs : Array Expr) : MetaM Expr := do
  let some B ← xs.reverse.findM? fun x => return (← inferType x).isConstOf ``Nat | throwError "no depth"
  mkAppM ``Hand.Tiny #[σ, ← mkAppM ``HPow.hPow #[mkNatLit 2, B]]

/-- Is this one of the predicates that are walked through? -/
def isPred (n : Name) : Bool := (`RangeLIS.Machine.C).isPrefixOf n && n.getString! == "Safe"

partial def order (n : Name) (st : NameSet × Array Name) : MetaM (NameSet × Array Name) := do
  if st.1.contains n then return st
  let mut st := (st.1.insert n, st.2)
  let v := ((← getConstInfo n).value?).get!
  for m in v.foldConsts #[] (fun n a => if isPred n && !a.contains n then a.push n else a) do st ← order m st
  return (st.1, st.2.push n)

/-- The lemma for the predicate `n`: `∀ args, all numbers fit → every domain among the arguments holds everywhere → n args`. -/
def statement (n : Name) : MetaM Expr := do
  forallTelescope (← getConstInfo n).type fun xs _ => do
    let σ := xs[0]!
    let mut hyps : Array Expr := #[mkApp (mkConst ``Free') σ]
    for x in xs do
      let t ← inferType x
      if t.isForall && (← forallTelescope t fun _ b => return b.isProp) then
        hyps := hyps.push (← forallTelescope t fun ys _ => mkForallFVars ys (mkAppN x ys))
    if deep.contains n then hyps := hyps.push (← depthOf σ xs)
    let rec go (i : Nat) (hs : Array Expr) : MetaM Expr := do
      if h : i < hyps.size then withLocalDeclD `h hyps[i] fun h => go (i + 1) (hs.push h)
      else mkForallFVars (xs ++ hs) (mkAppN (mkConst n) xs)
    go 0 #[]

/-- Solve one goal. -/
partial def solve (g : MVarId) (isDeep : Option Expr) (fuel : Nat := 300) : MetaM Unit := do
  let solve (g : MVarId) (fuel : Nat) := solve g isDeep fuel
  if fuel == 0 then throwError "too deep {g}"
  g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  let g ← g.change t
  if t.isConstOf ``True then g.assign (mkConst ``True.intro); return
  if t.isForall then
    let (_, g) ← g.intro1
    return ← solve g (fuel - 1)
  if t.isAppOfArity ``And 2 then
    let a ← mkFreshExprSyntheticOpaqueMVar t.appFn!.appArg!
    let b ← mkFreshExprSyntheticOpaqueMVar t.appArg!
    g.assign (← mkAppM ``And.intro #[a, b])
    solve a.mvarId! (fuel - 1); solve b.mvarId! (fuel - 1); return
  if t.isAppOfArity ``Exists 2 then
    let pre ← forallTelescope t.appFn!.appArg! fun ys _ => do mkLambdaFVars ys (← match isDeep with | some σ => depthOf σ ys | none => pure (mkConst ``True))
    let b ← mkFreshExprSyntheticOpaqueMVar ((mkApp t.appArg! pre).headBeta)
    g.assign (← mkAppOptM ``Exists.intro #[none, t.appArg!, pre, b])
    return ← solve b.mvarId! (fuel - 1)
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if d.type.isAppOf ``Free' then
        if t.isAppOf ``Free' then g.assign d.toExpr; return
        if t.isAppOfArity ``Setting.Half 2 then g.assign (mkApp3 (mkConst ``half_free) t.appFn!.appArg! d.toExpr t.appArg!); return
        if t.isAppOfArity ``Hand.Small 2 then g.assign (mkApp3 (mkConst ``small_free) t.appFn!.appArg! t.appArg! d.toExpr); return
        if t.isAppOfArity ``Eq 3 && t.appFn!.appArg!.isAppOf ``Setting.fits then g.assign (mkApp3 (mkConst ``fits_free) t.appFn!.appArg!.appFn!.appArg! d.toExpr t.appFn!.appArg!.appArg!); return
      let (xs, _, b) ← forallMetaTelescope d.type
      if (← isProp b) && !xs.isEmpty && (← isDefEq b t) then
        let ys ← xs.mapM (instantiateMVars ·)
        if ys.all (!·.hasExprMVar) then g.assign (mkAppN d.toExpr ys); return
  if t.isAppOfArity ``Hand.Tiny 2 then
    let (σ, a) := (t.appFn!.appArg!, t.appArg!)
    if a.isAppOfArity ``HAdd.hAdd 6 then
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Hand.Tiny #[σ, a.appArg!])
      g.assign (← mkAppM ``tiny_add #[σ, a.appArg!.appArg!, m])
      return ← solve m.mvarId! (fuel - 1)
    let mut fr := none
    let mut pd := none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if d.type.isAppOf ``Free' then fr := some d.toExpr
      if ← isDefEq d.type t then g.assign d.toExpr; return
      if d.type.isAppOf ``Paid then if ← isDefEq d.type.appArg! a.appArg! then pd := some d.toExpr
    if let (some h, some p) := (fr, pd) then g.assign (mkApp4 (mkConst ``paid_tiny) σ a.appArg! h p); return
    throwError "no depth known: {g}"
  if let some c := t.getAppFn.constName? then
    let l := c ++ `free
    if (← getEnv).contains l then
      let gs ← g.apply (mkConst l)
      for g in gs do solve g (fuel - 1)
      return
  let some v ← delta? t | throwError "open: {g}"
  solve (← g.change v.headBeta) (fuel - 1)

def prove (n : Name) : MetaM Unit := do
  let st ← statement n
  let m ← mkFreshExprSyntheticOpaqueMVar st
  let (ys, g) ← m.mvarId!.intros
  let g ← g.withContext do
    let some v ← delta? (← g.getType) | throwError "no value"
    g.change v.headBeta
  solve g (if deep.contains n then some (mkFVar ys[0]!) else none)
  addDecl (.thmDecl { name := n ++ `free, levelParams := [], type := st, value := ← instantiateMVars m })

/-- All predicates below `tops` that have no lemma yet. All failures are listed; then the command fails. -/
elab "free_lemmas" tops:ident+ : command => liftTermElabM do
  let mut st := (({} : NameSet), (#[] : Array Name))
  for n in tops do st ← order (← realizeGlobalConstNoOverloadWithInfo n) st
  let mut k : Nat := 0
  let mut bad : Array MessageData := #[]
  let mut names : Array Name := #[]
  for n in st.2 do
    unless (← getEnv).contains (n ++ `free) do
      try withCurrHeartbeats (prove n); k := k + 1 catch e =>
        names := names.push n
        bad := bad.push m!"{n}: {e.toMessageData}"
  logInfo m!"{k} lemmas, {st.2.size} predicates, {bad.size} failed: {names.toList}"
  unless bad.isEmpty do throwError "{bad.size} failed, first: {bad.toList.take 2}"

end RangeLIS.Machine.BelowFree

namespace RangeLIS.Machine

open C.RangeLIS.BelowHalf.Frame.Layers

set_option maxHeartbeats 4000000 in
free_lemmas eOpn.Safe ePush.Safe eAsk.Safe

end RangeLIS.Machine
