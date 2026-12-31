import RangeLIS.Machine.CubeOrder

/-!
# How the states of `cubeSlow` and `cubeSpace` are stored, and where the operations of `cubeSlow` may be called

The certificate of `cubeSlow` (made by the translator) says that `(cubeSlow T M R).start` and `.step` are programs of the machine, on certain domains. Here
the parts of this statement get names: `slowTy`, how a state of `cubeSlow` is stored; `slowStartDom`, `slowStepDom`, the conditions `Safe` of its two
operations (the numbers that they make fit into a word, and the jobs that they order cost at most `lim`). `slow_cert` is the certificate with these names.

Chosen here: the table of ranks may be read everywhere (its indices are bounded by their types); the two functions that a strip keeps may be asked at all
numbers of at most half a word (`Setting.Half`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Lean Meta Elab Command in
/-- `name_parts f`: names for the type and the domains in the certificate of `cubeSlow`, abstracted over what they depend on. -/
elab "name_parts" : command => liftTermElabM do
  let cert := `RangeLIS.Machine.C.DynLIS.CubeOuter.cubeSlow.cert
  let add (n : Name) (e : Expr) : MetaM Unit := do
    let e ← instantiateMVars e
    addDecl (.defnDecl { name := n, levelParams := [], type := ← inferType e, value := e, hints := .abbrev, safety := .safe })
    setReducibleAttribute n
  forallTelescope (← getConstInfo cert).type fun xs concl => do
    let some E := concl.getAppArgs[7]? | throwError "conclusion"
    let as := E.getAppArgs
    -- ChainOps.ty : γ' M' R' σ γ'_ty gk gK fk fK ndom0 dom1 ndom2 dom3
    unless as.size == 13 do throwError "{toString as.size} arguments"
    let vars (names : List Name) : MetaM (Array Expr) := xs.filterM fun x => return names.contains (← x.fvarId!.getUserName).eraseMacroScopes
    let ty := as[4]!
    let tyVars ← vars [`σ, `gk, `gK, `lK, `dom_1, `dom_2]
    add `RangeLIS.Machine.SlowState as[0]!
    add `RangeLIS.Machine.slowTyOf (← mkLambdaFVars tyVars ty)
    let kv ← vars [`gk, `gK, `lK]
    add `RangeLIS.Machine.slowFkOf (← mkLambdaFVars kv as[7]!)
    add `RangeLIS.Machine.slowFKOf (← mkLambdaFVars kv as[8]!)
    let dv ← vars [`σ, `T, `M, `R, `dom_0, `dom_1, `dom_2]
    add `RangeLIS.Machine.slowReadA (← mkLambdaFVars dv as[9]!)
    add `RangeLIS.Machine.slowStartOf (← mkLambdaFVars dv as[10]!)
    add `RangeLIS.Machine.slowReadB (← mkLambdaFVars dv as[11]!)
    add `RangeLIS.Machine.slowStepOf (← mkLambdaFVars dv as[12]!)

name_parts

/-- The constants for functions among the arguments. They are not tuned. -/
abbrev cgk : ℕ := 10 ^ 14
abbrev cgK : ℕ := 10 ^ 26
/-- The constant for the unpaid work of the jobs of `cubeSlow`. -/
abbrev clK : ℕ := 10 ^ 40

/-- How a state of `cubeSlow` is stored. All numbers in it fit into a word. -/
noncomputable def slowTy (σ : Setting) : Ty SlowState := slowTyOf (σ := σ) (dom_1 := σ.Half) (dom_2 := σ.Half) (gk := cgk) (gK := cgK) (lK := clK)

/-- **The conditions of the preprocessing of `cubeSlow`.** -/
def slowStart (σ : Setting) (T M R : ℕ) : ℕ → DirectLIS.Tape (DirectLIS.Shared.Scale M) R → DynLIS.Arr → Prop :=
  slowStartOf (σ := σ) T M R (dom_0 := fun _ _ _ _ _ => True) (dom_1 := σ.Half) (dom_2 := σ.Half)

/-- **The conditions of an assignment of `cubeSlow`.** -/
def slowStep (σ : Setting) (T M R : ℕ) : DirectLIS.Tape (DirectLIS.Shared.Scale M) R → SlowState → DirectLIS.Op → Prop :=
  slowStepOf (σ := σ) T M R (dom_0 := fun _ _ _ _ _ => True) (dom_1 := σ.Half) (dom_2 := σ.Half)

end RangeLIS.Machine

auto DynLIS.CubeOuter.startPrice
