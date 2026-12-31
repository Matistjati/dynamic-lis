import RangeLIS.Machine.Blocks

/-!
# Short names for the conditions of the operations, as the block uses them

In `Blocks*.lean` the parts call each other through records of operations, and `C.f.Safe` has one argument for the domain of each operation. In the program all of them are fixed: the domains that stand in the
type of `C.….sideOps.cert`, `legsAt.cert`, `shortsAt.cert`. Written out they fill pages. Here:

* `Dom.legs.A_dom9 σ` and so on: these domains, under the name of the argument. They are read off the types of the three certificates, not typed in.
* `Own.K8.toggleS σ L z` and so on: `C.….K8.toggleS.Safe` with the real parts and these domains filled in. Reducible, so a proof of it is a proof of the condition that a program with these indices has to meet.
* `Own.legBuild`, `Own.shortRead`, …: the conditions of the seven operations of `legsAt` and `shortsAt`. For `shortsAt` the domain of the two cuts is `σ.Half`.

Nothing is proved here.
-/

set_option autoImplicit false

open Lean Meta Elab Command

namespace RangeLIS.Machine

namespace OwnTac

abbrev K := `DynLIS.CubeBlock
abbrev Cn := `RangeLIS.Machine.C

def isDom (n : Name) : Bool := (n.toString.splitOn "dom").length > 1

/-- The arguments of `f` where it is first used in `e`. -/
def argsOf (e : Expr) (f : Name) : MetaM (Array Expr) := do
  let some a := e.find? (·.isAppOf f) | throwError "{f} not found"
  return a.getAppArgs

def binders (f : Name) : MetaM (Array Name) := do
  forallTelescope (← getConstInfo f).type fun xs _ => xs.mapM fun x => return (← x.fvarId!.getUserName).eraseMacroScopes

/-- All outer arguments explicit. -/
partial def explicit : Expr → Expr
  | .lam n d b _ => .lam n d (explicit b) .default
  | e => e

def addAbbrev (n : Name) (e : Expr) : MetaM Unit := do
  let e := explicit (← instantiateMVars e)
  addAndCompile <| .defnDecl { name := n, levelParams := [], type := ← inferType e, value := e, hints := .abbrev, safety := .safe }
  setReducibleAttribute n

/-- Define `Dom.g.x σ` for each domain argument `x` of `f` in `e`. -/
def takeDoms (g : Name) (σ e : Expr) (f : Name) : MetaM Unit := do
  let as ← argsOf e f
  for a in as, n in ← binders f do
    if isDom n then addAbbrev (`RangeLIS.Machine.Dom ++ g ++ n) (← mkLambdaFVars #[σ] a)

/-- The domains of the operations in a record type `X.ty σ τ gk gK fk fK dom …`, with their names. -/
def tyDoms (ty : Expr) : MetaM (Array (Name × Expr)) := do
  let some v := (← getConstInfo ty.getAppFn.constName!).value? | throwError "no value"
  let ns ← lambdaTelescope v fun xs _ => xs.mapM fun x => return (← x.fvarId!.getUserName).eraseMacroScopes
  return (ns.zip ty.getAppArgs).filter fun p => isDom p.1

/-- The type of a certificate `Cert σ n K ρ e c T k`: `T`. -/
def certTy (b : Expr) : MetaM Expr := do
  unless b.isAppOf ``Cert do throwError "no certificate"
  return b.appFn!.appArg!

end OwnTac

open OwnTac in
/-- All domains. -/
elab "take_domains" : command => liftTermElabM do
  let s := Cn ++ K
  forallTelescope (← getConstInfo (Cn ++ `DynLIS.CubeOuter.sideOps.cert)).type fun xs b => do
    takeDoms `legs xs[0]! b (s ++ `K8.buildS.Safe)
    let b := (← argsOf b (s ++ `K8.buildS.Safe)).foldl mkApp (mkConst ``True)
    takeDoms `sel xs[0]! b (s ++ `K5.buildS.Safe)
    let as ← argsOf b (s ++ `K6.buildT.Safe)
    for a in as, n in ← binders (s ++ `K6.buildT.Safe) do
      if isDom n && n.toString.startsWith "O_" then addAbbrev (`RangeLIS.Machine.Dom.strip ++ n) (← mkLambdaFVars #[xs[0]!] a)
  for (f, g) in [(`legsAt, [`legBuild, `legFront, `legBack, `legEvent]), (`shortsAt, [`shortBuild, `shortRead, `shortEvent])] do
    forallTelescope (← getConstInfo (Cn ++ `DynLIS.CubeOuter ++ f ++ `cert)).type fun xs b => do
      let σ := xs[0]!
      let half ← withLocalDeclD `a (mkConst ``Int) fun a => do mkLambdaFVars #[a] (← mkAppM ``Setting.Half #[σ, a])
      let ds ← xs.filterM fun x => return isDom (← x.fvarId!.getUserName)
      let b := b.replaceFVars ds (ds.map fun _ => half)
      let T ← certTy b
      let mut here := #[]
      for m in [`σ, `T, `n, `l, `r] do
        if let some x ← xs.findM? fun x => return (← x.fvarId!.getUserName).eraseMacroScopes == m then here := here.push x
      let doms := (← tyDoms T).map (·.2)
      unless doms.size == g.length do throwError "{f}: {doms.size} operations"
      for d in doms, n in g do addAbbrev (`RangeLIS.Machine.Own ++ n) (← mkLambdaFVars here d)
      -- the domains of the record below
      let h := if f == `legsAt then `K9.legBuildS.Safe else `K9.shortBuildS.Safe
      takeDoms (if f == `legsAt then `face else `whole) σ b (s ++ h)

namespace OwnTac

/-- What is filled in: real parts and their types. -/
def fill (g : Name) (n : Name) (d : Expr) : MetaM (Option Expr) := do
  let c (s : Name) := mkConst (K ++ s)
  let strip := mkApp (c `K6.Strip) (c `CellSum)
  let sel := mkApp (c `K5.Sel) (c `SegMap)
  if d.isSort then
    return some (← match g, n with
      | `legs, `γ => pure (c `K4.Snap) | `legs, `τ => pure strip | `legs, `σ => pure sel | `legs, `δ => pure (c `CellSum)
      | `sel, _ => pure (c `SegMap) | `strip, _ => pure (c `CellSum) | `whole, _ => pure strip
      | `face, _ => mkAppM (K ++ `K8.Leg) #[c `K4.Snap, strip, sel, c `CellSum]
      | _, _ => throwError "{g} {n}")
  if d.isAppOf (K ++ `K8.Parts) then
    return some (← mkAppM (K ++ `K8.Parts.mk) #[c `domOps, c `snapOps, ← mkAppM (K ++ `K5.selOps) #[c `mapOps], ← mkAppM (K ++ `stripOps) #[c `domOps], c `waveOps])
  if d.isAppOf (K ++ `MapOps) then return some (c `mapOps)
  if d.isAppOf (K ++ `DomOps) then return some (c `domOps)
  if d.isAppOf (K ++ `SideOps) then return some (mkConst `DynLIS.CubeOuter.sideOps)
  if d.isAppOf (K ++ `StripOps) then return some (← mkAppM (K ++ `stripOps) #[c `domOps])
  return none

partial def own (g f : Name) : MetaM Unit := do
  let σty := mkConst ``Setting
  withLocalDeclD `σ σty fun σ => do
    let rec go (ty : Expr) (e : Expr) (keep : Array Expr) (last : Name) : MetaM Unit := do
      match ty with
      | .forallE n d b _ =>
        let n := n.eraseMacroScopes
        let dn := `RangeLIS.Machine.Dom ++ g ++ n
        let next (a : Expr) (keep : Array Expr) := go (b.instantiate1 a) (mkApp e a) keep n
        if isDom n && (← getEnv).contains dn then return ← next (mkApp (mkConst dn) σ) keep
        if let some a ← fill g n d then return ← next a keep
        withLocalDeclD n d fun x => next x (keep.push x)
      | _ => addAbbrev (`RangeLIS.Machine.Own ++ f) (← mkLambdaFVars (#[σ] ++ keep) e)
    let s := Cn ++ K ++ f ++ `Safe
    go ((← getConstInfo s).type.bindingBody!.instantiate1 σ) (mkApp (mkConst s) σ) #[] `σ

end OwnTac

/-- `own_safe g in f …`: `Own.f` for functions of one group. -/
elab "own_safe " g:ident " in " fs:ident+ : command => liftTermElabM do
  for f in fs do try OwnTac.own g.getId f.getId catch e => logErrorAt f e.toMessageData

take_domains

own_safe sel in K5.ask K5.bld K5.buildS K5.colsOf K5.corner K5.env K5.fix K5.flatAt K5.kids K5.locate K5.probeS K5.shift K5.sourceS K5.srcsOf K5.stripS K5.wins
own_safe strip in K6.beatCols K6.buildT K6.fill K6.kerB K6.kread K6.leftE K6.newKer K6.newKers K6.nodeE K6.open' K6.patch K6.rightE K6.shift K6.sideB K6.togT
own_safe legs in K8.Stage.probe K8.boxS K8.buildS K8.carryS K8.crossS K8.editS K8.enterS K8.headS K8.isNewS K8.liftS K8.liveS K8.passesS K8.piecesS K8.readS K8.scoreS K8.stagesS K8.stripsS K8.toggleS
own_safe face in K9.legBackS K9.legBuildS K9.legEventS K9.legFrontS
own_safe whole in K9.shortBuildS K9.shortEventS K9.shortReadS

/-! The operations of the parts, as `Legs*.lean` calls them -/

abbrev Own.snapBuild := Dom.legs.A_dom3
abbrev Own.snapRead := Dom.legs.A_dom4
abbrev Own.selBuild := Dom.legs.A_dom9
abbrev Own.selProbe := Dom.legs.A_dom14
abbrev Own.selSource := Dom.legs.A_dom19
abbrev Own.selStrip := Dom.legs.A_dom24
abbrev Own.stripBuild := Dom.legs.A_dom27
abbrev Own.stripRead := Dom.legs.A_dom28
abbrev Own.stripToggle := Dom.legs.A_dom29
abbrev Own.wavePass := Dom.legs.A_dom32
abbrev Own.waveEdit := Dom.legs.A_dom35

end RangeLIS.Machine
