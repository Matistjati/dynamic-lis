import RangeLIS.Machine.Pairs
import RangeLIS.Machine.Later
import RangeLIS.Machine.Log

/-! # `auto f`: translate `f`, everything it calls, and encode all types on the way -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace RangeLIS.Machine.Tr

/-- Translate, and `encode` the types that are missing. -/
partial def attempt (f : Name) (fuel : Nat := 200) : CommandElabM (Option MessageData) := do
  if (← failed.get).contains f then return some "failed before"
  let s ← MonadState.get
  missing.set none
  goodEnv.set none
  try
    liftTermElabM <| withOptions options <| withCurrHeartbeats <| Tr.twice f
    return none
  catch ex =>
    MonadStateOf.set s
    if let some e ← goodEnv.get then setEnv e
    if ex.isRuntime then failed.modify (·.insert f); return some "too slow"
    match ← missing.get with
    | some U =>
      if fuel == 0 then return some ex.toMessageData
      try encodeAll U catch ex' => return some m!"encode {U}: {ex'.toMessageData} ({ex.toMessageData})"
      failed.set {}
      attempt f (fuel - 1)
    | none => failed.modify (·.insert f); return some ex.toMessageData

/-- The conditions `f.req_i ≤ X` on the constants `X` of functions and of deferred work must have a solution; a definition that uses its own result
as an operation may ask for `X ≥ 2 X + 1`. This tries one choice with `fk ≪ gk ≪ jk ≪ x_gk ≪ fK ≪ gK ≪ x_gK ≪ lK`. (`K` is free: it is chosen last.) -/
def unsat (f : Name) : MetaM (Array String) := do
  let some info := (← getEnv).find? (`RangeLIS.Machine.C ++ f ++ `cert) | return #[]
  forallTelescope info.type fun xs _ => do
    let value (x : Expr) : MetaM (Option Expr) := do
      let n := (← x.fvarId!.getUserName).eraseMacroScopes.toString
      let v := if n == "gk" then 12 else if n == "gK" then 24 else if n == "jk" then 16 else if n == "lK" then 40 else if n.endsWith "_gk" then 18 else if n.endsWith "_gK" then 26 else if n.endsWith "_fk" then 10 else if n.endsWith "_fK" then 22 else 0
      return if v == 0 || !(← inferType x).isConstOf ``Nat then none else some (mkRawNatLit (10 ^ v))
    let vals ← xs.mapM value
    let mut out := #[]
    for x in xs do
      let t ← inferType x
      if t.isAppOf ``LE.le && t.appArg!.isFVar then
        let some b := (xs.zip vals).findSome? fun (y, v) => if y == t.appArg! then v else none | continue
        let a := t.appFn!.appArg!.replaceFVars xs (xs.zip vals |>.map fun (y, v) => v.getD y)
        match ← evalNat? a, b.rawNatLit? with
        | some u, some v => if u > v then out := out.push s!"{← ppExpr t}: {u} > {v}"
        | _, _ => out := out.push s!"{← ppExpr t}: not a number"
    return out

/-- `translate`, and `encode` for all types that are needed. -/
elab "auto " fs:ident+ : command => do
  for f in fs do
    let t0 ← IO.monoMsNow
    match ← attempt (← liftCoreM (realizeGlobalConstNoOverloadWithInfo f)) with
    | none =>
      logInfo m!"{f}: {(← IO.monoMsNow) - t0} ms with everything it needs"
      for l in ← liftTermElabM (do unsat (← realizeGlobalConstNoOverloadWithInfo f)) do logWarning l
    | some m => throwError m

end RangeLIS.Machine.Tr
