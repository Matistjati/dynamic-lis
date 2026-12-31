import RangeLIS.Machine.CubeTypes
import RangeLIS.Machine.BlocksOps

/-!
# Short names for the conditions of the outer layers, as `cubeSpace` uses them

As `BlocksOps.lean`, for the layers O3 to O6: the domains in the types of `C.….blockAt.cert`, `longAt.cert`, `shortAt.cert`, `kitAt.cert` get names. They are read off the types, not typed in.

* `Own.layerBuild σ T n l r d w pts vals ps`, …: the five operations of a layer (`longAt`).
* `Own.partBuild σ n l r d w pts vals ps`, …: the five operations of a short part (`shortAt`).
* `Own.tabBuild`, `Own.tabNear`, `Own.tabPut`, `Own.layerHalf`: the table and the second half of a leg, as the local event uses them.
* `Own.blockBuild σ M R T c n l r ω d Z`, …: the four operations of a block (`blockAt`). The tape is readable everywhere, and functions are asked at `σ.Half`.

No claims here. `CubeStartSafe.lean` uses `Own.blockBuild` for the domain that stands in the condition of `cubeSlow`, so the names are the right ones.
To open one of them: `intros` first (there are hypotheses `True`), then `refine ⟨?_, …⟩`.
-/

set_option autoImplicit false

open Lean Meta Elab Command

namespace RangeLIS.Machine

syntax opName := ident " as " ident

open OwnTac in
/-- `take_ops f : dom2 as blockBuild, …`: `Own.blockBuild` is the domain `dom2` in the type of the certificate of `f`. -/
elab "take_ops " f:ident " : " ps:opName,+ : command => liftTermElabM do
  forallTelescope (← getConstInfo (Cn ++ `DynLIS.CubeOuter ++ f.getId ++ `cert)).type fun xs b => do
    let σ := xs[0]!
    let half ← withLocalDeclD `a (mkConst ``Int) fun a => do mkLambdaFVars #[a] (← mkAppM ``Setting.Half #[σ, a])
    let name (x : Expr) : MetaM Name := return (← x.fvarId!.getUserName).eraseMacroScopes
    let ds ← xs.filterM fun x => return isDom (← x.fvarId!.getUserName)
    let vs ← ds.mapM fun d => do
      let ty ← inferType d
      if ty == (← mkArrow (mkConst ``Int) (mkSort .zero)) then return half
      forallTelescope ty fun ys _ => mkLambdaFVars ys (mkConst ``True)
    let T ← certTy (b.replaceFVars ds vs)
    let mut here := #[]
    for m in [`σ, `M, `R, `T, `c, `n, `l, `r] do
      if let some x ← xs.findM? fun x => return (← name x) == m then here := here.push x
    let doms ← tyDoms T
    for p in ps.getElems do
      let `(opName| $a as $o) := p | throwUnsupportedSyntax
      let some d := doms.find? (·.1 == a.getId) | throwErrorAt a "no such domain"
      addAbbrev (`RangeLIS.Machine.Own ++ o.getId) (← mkLambdaFVars here d.2)

take_ops blockAt : dom2 as blockBuild, dom4 as blockProbe, dom9 as blockExternal, dom13 as blockEvent
take_ops longAt : dom1 as layerBuild, dom3 as layerProbe, dom6 as layerShift, dom8 as layerAdmit, dom10 as layerEvent
take_ops shortAt : dom1 as partBuild, dom3 as partProbe, dom6 as partShift, dom8 as partAdmit, dom10 as partEvent
take_ops kitAt : dom14 as tabBuild, dom15 as tabNear, dom16 as tabPut, dom28 as layerHalf

end RangeLIS.Machine
