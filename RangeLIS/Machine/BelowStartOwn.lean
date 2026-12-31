import RangeLIS.Machine.BelowTop
import RangeLIS.Machine.BlocksOps

/-!
# Short names for the conditions of the n^(4/9) structure

As `BlocksOps.lean`: in `C.….tBuild.Safe` (a new term) the conditions of the parts occur with all their domains, which fill pages. Here they get names. They are read off the definition, not typed in; functions are asked at
`σ.Half`, the domain `Below.dom` of the jobs.

* `Own.kitRd`, `kitFix`, `kitBuild`, `kitEdit`, `kitApply`, `kitShift`, `kitRaw σ env …`: the seven operations of a small piece (`kitS env`), with the arguments of `Kit`. `Own.startBuild`, `Own.startRoot`: the first vectors.
* `Own.geo0 σ q`, …, `Own.geo8`: the nine operations of an inner index at the spot `q` (`Piece.innerK`): short (setup, build, read, event) and leg (setup, build, read first, read second, event).
* `Own.pieceBuild σ q I Z`: a new small piece; `Own.ofPieceBuild` with its names. `Own.leafBuild`, `Own.lowBuild`, `Own.highBuild σ env e`: a new term of each kind.

Nothing is proved here.
-/

set_option autoImplicit false

open Lean Meta Elab Command

namespace RangeLIS.Machine

namespace OwnTac

/-- The body of `C.f.Safe` with the domains `ℤ → Prop` filled in. -/
def openSafe {α : Type} (f : Name) (k : Expr → Expr → MetaM α) : MetaM α := do
  lambdaTelescope (← getConstInfo (Cn ++ f ++ `Safe)).value! fun xs b => do
    let σ := xs[0]!
    let half ← withLocalDeclD `a (mkConst ``Int) fun a => do mkLambdaFVars #[a] (← mkAppM ``Setting.Half #[σ, a])
    let ds ← xs.filterM fun x => return isDom (← x.fvarId!.getUserName)
    let b ← Core.betaReduce (b.replaceFVars ds (ds.map fun _ => half))
    k σ b

end OwnTac

syntax ownItem := ident " as " ident

open OwnTac in
/-- `own_args g in f : a as b, …`: `Own.b σ` is the argument `a` of the condition of `g`, where it first occurs in that of `f`. -/
elab "own_args " g:ident " in " f:ident " : " ps:ownItem,+ : command => liftTermElabM do
  openSafe f.getId fun σ b => do
    let s := Cn ++ g.getId ++ `Safe
    let some a := b.find? (·.isAppOf s) | throwError "{s} not found"
    let ns ← binders s
    for p in ps.getElems do
      let `(ownItem| $x as $o) := p | throwUnsupportedSyntax
      let some i := ns.idxOf? x.getId | throwErrorAt x "no such argument, there are {ns}"
      let d := a.getArg! i
      if d.hasLooseBVars then throwErrorAt x "depends on more"
      addAbbrev (`RangeLIS.Machine.Own ++ o.getId) (← mkLambdaFVars #[σ] d)

namespace OwnTac

/-- Applies `e` to those of `us` that are fixed (domains, types, closed records) and to new variables for the others. -/
partial def fillArgs (us : Array Expr) (i : ℕ) (e ty : Expr) (keep : Array Expr) (k : Expr → Array Expr → MetaM Unit) : MetaM Unit := do
  match ty with
  | .forallE n d t _ =>
    let x := us[i]!
    let n := n.eraseMacroScopes
    let fixed := i == 0 || isDom n || d.isSort || (!x.hasLooseBVars && !x.isFVar && !d.isConstOf ``Nat && !d.isConstOf ``Int && !d.isAppOf ``List)
    if fixed && !x.hasLooseBVars then fillArgs us (i + 1) (mkApp e x) (t.instantiate1 x) keep k
    else withLocalDeclD n d fun y => fillArgs us (i + 1) (mkApp e y) (t.instantiate1 y) (keep.push y) k
  | _ => k e keep

end OwnTac

open OwnTac in
/-- `own_app g in f as o`: `Own.o` is the condition of `g`, where it first occurs in that of `f`; its domains are filled in, and types and records that do not depend on more. Arguments of `f` that the domains use come first. -/
elab "own_app " g:ident " in " f:ident " as " o:ident : command => liftTermElabM do
  openSafe f.getId fun σ b => do
    let s := Cn ++ g.getId ++ `Safe
    let some a := b.find? (·.isAppOf s) | throwError "{s} not found"
    let ns ← binders s
    let us := a.getAppArgs
    unless us.size == ns.size do throwError "{us.size} arguments of {ns.size}"
    fillArgs us 0 (mkConst s) (← getConstInfo s).type #[] fun e keep => do
      let e' ← mkLambdaFVars keep e
      let more := (← getLCtx).getFVars.filter fun x => x != σ && e'.containsFVar x.fvarId!
      addAbbrev (`RangeLIS.Machine.Own ++ o.getId) (← mkLambdaFVars (#[σ] ++ more) e')

own_args RangeLIS.BelowHalf.Frame.lowBuild in RangeLIS.BelowHalf.Frame.Layers.tBuild : kit_dom0 as kitSetup, kit_dom1 as kitRd, kit_dom2 as kitFix, kit_dom3 as kitBuild, kit_dom4 as kitEdit, kit_dom5 as kitApply,
  kit_dom6 as kitShift, kit_dom7 as kitRaw, start_dom0 as startSetup, start_dom1 as startBuild, start_dom2 as startRoot
own_args RangeLIS.BelowHalf.Piece.build in RangeLIS.BelowHalf.Frame.Layers.tBuild : K_dom0 as geo0, K_dom1 as geo1, K_dom2 as geo2, K_dom3 as geo3, K_dom4 as geo4, K_dom5 as geo5, K_dom6 as geo6, K_dom7 as geo7, K_dom8 as geo8
own_app RangeLIS.BelowHalf.Frame.leafBuild in RangeLIS.BelowHalf.Frame.Layers.tBuild as leafBuild
own_app RangeLIS.BelowHalf.Frame.lowBuild in RangeLIS.BelowHalf.Frame.Layers.tBuild as lowBuild
own_app RangeLIS.BelowHalf.Route.High.build in RangeLIS.BelowHalf.Frame.Layers.tBuild as highBuild
own_app RangeLIS.BelowHalf.Route.OfPiece.build in RangeLIS.BelowHalf.Frame.Layers.tBuild as ofPieceBuild
own_app RangeLIS.BelowHalf.Piece.build in RangeLIS.BelowHalf.Frame.Layers.tBuild as pieceBuild

end RangeLIS.Machine
