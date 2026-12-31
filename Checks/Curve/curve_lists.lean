/-! **Lists that are made without a step, and who takes them.**  A field of a kit like `stand`, `Array.toList`, `List.mapIdx` gives a list for free; that is right only if the function that takes it goes to its END and pays for each element.  `#free_lists` prints each pair (definition, maker of the list, taker). Appended to curve_old.lean.-/
namespace FreeLists
open Lean Meta Elab Command
/-- the head of a term that computes a list outside of `Steps`: not a constructor, not a stored field, not a `match` -/
def maker? (e : Expr) : MetaM (Option Name) := do
  let e := e.consumeMData.headBeta
  let .const c _ := e.getAppFn.consumeMData | return none
  if [``List.nil, ``List.cons, ``List.tail, ``Option.getD, ``Prod.fst, ``Prod.snd, ``ite, ``dite, ``Option.casesOn].contains c || (← isMatcher c) || (← getEnv).isConstructor c || c.isInternal then return none
  let t ← try whnfR (← inferType e) catch _ => return none
  if !t.isAppOf ``List then return none
  if c != ``Array.toList then if let some i ← getProjectionFnInfo? c then if e.getAppNumArgs == i.numParams + 1 then return none  -- a list that is stored
  return some c
partial def go (e : Expr) (taker : Name) (out : Array (Name × Name)) : MetaM (Array (Name × Name)) := do
  let e := e.consumeMData
  let out := match ← maker? e with | some c => out.push (c, taker) | none => out
  match e with
  | .lam .. => lambdaBoundedTelescope e 1 fun _ b => go b `RESULT out
  | .letE n t v b nd => do
    let out ← go v `LET out
    withLetDecl n t v (nondep := nd) fun x => go (b.instantiate1 x) taker out
  | .proj _ _ s => go s `PROJ out
  | .app .. =>
    let f := e.getAppFn
    let mut o := out
    if f.isLambda then return ← go e.headBeta taker out
    let n := match f.consumeMData with | .const c _ => c | .fvar _ => `VARIABLE | _ => `OTHER
    let through := n == ``ite || n == ``dite || n == ``Pure.pure || n == ``RangeLIS.Steps.mk || (← isMatcher n)
    for a in e.getAppArgs do o ← go a (if through && !a.isLambda then taker else n) o
    return o
  | _ => return out
elab "#free_lists " x:ident* : command => liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) do
  let (_, L) ← (x.toList.forM fun r => OldState.reach r.getId : StateRefT NameSet MetaM Unit).run {}
  let mut r : Array String := #[]
  for n in L.toList do
    let some b ← OldState.bodyOf n | continue
    for (c, t) in ← go b n #[] do r := r.push s!"LIST {n} | {c} | {t}"
  logInfo s!"FREELISTS {L.toList.length} definitions\n{"\n".intercalate (r.qsort (· < ·)).toList.eraseDups}"
end FreeLists
/-- planted: one layer is taken from a list that was made for all layers -/
def Planted.oneLayer (T : RangeLIS.Curve.Ind.TermKit) (γ : ℕ) := fun C => RangeLIS.Curve.Little.nthT (T.stand C) γ
