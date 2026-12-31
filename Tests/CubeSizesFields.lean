module

public import RangeLIS.CubeSpace.SizeClosed
public meta import RangeLIS.CubeSpace.SizeClosed

/-!
The program is that of `BelowSizesFields.lean`, for the state of `cubeSpace`. It collects all types that occur in the state. For each constructor and each field it derives from the type of the
field what a bound has to say, and proves that the definition in `Words` or `Nums` implies this. A number above the bound in a field with "ok" is therefore refused. The command fails if anything else is left
than the fields named at the end, each of which is excepted by design or treated by hand below.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.SizeFields

open CubeBlock Words
open RangeLIS.Corridor (Later)

/-! The definitions of `Words` that take a condition for a part, with the condition that `Words.state` puts there, and with one bound `B` for all numbers and `C` for the two budgets. -/

namespace P

abbrev frontP (B : ℤ) : Front LegT RowTree → Prop := Words.front B fun i => inside B B (.inl i)
abbrev layerP (B : ℤ) : Layer LegT RowTree → Prop := layer B fun i => inside B B (.inl i)
abbrev shortP (B : ℤ) : ShortPart ShortT RowTree → Prop := shortPart B fun i => inside B B (.inr i)
abbrev roomP (B : ℤ) : Room (Layer LegT RowTree) (ShortPart ShortT RowTree) → Prop := room B (fun i => inside B B (.inl i)) fun i => inside B B (.inr i)
abbrev treeP (B : ℤ) : O5.Tr (Room (Layer LegT RowTree) (ShortPart ShortT RowTree)) → Prop :=
  tr B (room B (fun i => inside B B (.inl i)) fun i => inside B B (.inr i))
abbrev scaleP (B : ℤ) : O5.Row (Layer LegT RowTree) (ShortPart ShortT RowTree) → Prop := scale B (fun i => inside B B (.inl i)) fun i => inside B B (.inr i)
abbrev stageP (B : ℤ) : Slow.Stage BlockT → Prop := stage B B B
abbrev workP (B : ℤ) : Later (Slow.Stage BlockT) → Prop := later (stage B B B)
abbrev jobP (B : ℤ) : Slow.Job BlockT → Prop := job B B B
abbrev slotP (B : ℤ) : Slow.Slot BlockT → Prop := slot B B B
abbrev chainP (B : ℤ) (C : ℕ) : Slow.Chain BlockT → Prop := chain B B B C
abbrev madeP (B : ℤ) (C : ℕ) : Slow.Chain BlockT × Arr → Prop := made B B B C
abbrev orderP (B : ℤ) (C : ℕ) : Later (Slow.Chain BlockT × Arr) → Prop := later (made B B B C)
abbrev nextP (B : ℤ) (C : ℕ) : Space.Next (Slow.Chain BlockT) → Prop := next B B B C
abbrev stateP (B : ℤ) (C : ℕ) : Space.State (Slow.Chain BlockT) → Prop := state B B B C C

end P

open Lean Meta Elab Command Term Tactic
open RangeLIS.Steps (val_bind val_pure val_tick)

/-- For each type its definition: all constants `p : ℤ → T → Prop` in `Words`, `CubeBlock.Nums` and `P`; those with a second bound (`P.p B C`, `Nums.p B A`) get `C`, or `B`
again. -/
def preds (C : Expr) : MetaM (Array (Name × Expr × Expr)) := do
  let env ← getEnv
  let mut out := #[]
  for (n, c) in env.constants.map₁.toList ++ env.constants.map₂.toList do
    -- `Nums.cut` also asks for the size of the array, which is not a field; so an array of points is looked at element by element
    if n == ``DynLIS.CubeBlock.Nums.cut then continue
    if (n.getPrefix == `DynLIS.CubeOuter.Words || n.getPrefix == `DynLIS.CubeOuter.SizeFields.P || n.getPrefix == `DynLIS.CubeBlock.Nums) && !n.isInternal then
      if let .defnInfo d := c then
        if let .forallE _ b (.forallE _ T (.sort .zero) _) _ := d.type then
          if b.isConstOf ``Int && !T.hasLooseBVars then out := out.push (n, T, Lean.mkConst n)
        if let .forallE _ b (.forallE _ c (.forallE _ T (.sort .zero) _) _) _ := d.type then
          if b.isConstOf ``Int && c.isConstOf ``Nat && !T.hasLooseBVars then
            out := out.push (n, T, .lam `B (Lean.mkConst ``Int) (.app (.app (Lean.mkConst n) (.bvar 0)) C) .default)
          if b.isConstOf ``Int && c.isConstOf ``Int && !T.hasLooseBVars then
            out := out.push (n, T, .lam `B (Lean.mkConst ``Int) (.app (.app (Lean.mkConst n) (.bvar 0)) (.bvar 0)) .default)
  return out

structure Rep where
  ok : Nat := 0
  numbers : Nat := 0
  bad : Array String := #[]
  skip : Array String := #[]

partial def norm (T : Expr) : MetaM Expr := do whnf T

/-- The condition that a value `x` of the type `F` needs, from the type alone. `none`: no number inside. -/
partial def need (ps : Array (Name × Expr × Expr)) (B x F : Expr) (note : String → MetaM Unit) : MetaM (Option Expr) := do
  let F ← norm F
  if F.isConstOf ``Int then return some (← mkAppM ``LE.le #[← mkAppM ``abs #[x], B])
  if F.isConstOf ``Nat then return some (← mkAppM ``LE.le #[← mkAppOptM ``Nat.cast #[Lean.mkConst ``Int, none, x], B])
  if F.isConstOf ``Bool then note "Bool"; return none
  if F.isForall then note "FUNCTION"; return none
  for (_, T, P) in ps do
    if ← withReducible (isDefEq T F) then return some ((mkApp2 P B x).headBeta)
  for (_, T, P) in ps do
    if ← isDefEq T F then return some ((mkApp2 P B x).headBeta)
  let all (G : Expr) (mem : Expr → MetaM Expr) : MetaM (Option Expr) := withLocalDeclD `y G fun y => do
    let some c ← need ps B y G note | return none
    let m ← mem y
    return some (← mkForallFVars #[y] (← mkArrow m c))
  match F.getAppFnArgs with
  | (``List, #[G]) | (``Array, #[G]) => all G fun y => mkAppM ``Membership.mem #[x, y]
  | (``Option, #[G]) => all G fun y => do mkEq x (← mkAppM ``Option.some #[y])
  | (``Prod, #[G, H]) => do
    let a ← need ps B (← mkAppM ``Prod.fst #[x]) G note
    let b ← need ps B (← mkAppM ``Prod.snd #[x]) H note
    match a, b with
    | some a, some b => return some (mkAnd a b)
    | some a, none => return some a
    | none, b => return b
  | (``DynLIS.CubeBlock.K3.Tr, #[G]) => do
    let c ← withLocalDeclD `y G fun y => do
      let some c ← need ps B y G note | return none
      return some (← mkLambdaFVars #[y] c)
    let some c := c | return none
    return some (← mkAppM ``DynLIS.CubeBlock.Nums.tr #[c, x])
  | (n, _) =>
    if let some info := getStructureInfo? (← getEnv) n then
      let mut out : Option Expr := none
      for f in info.fieldNames.reverse do
        let y ← mkProjection x f
        let c ← need ps B y (← inferType y) (fun s => note s!"{f}: {s}")
        out := match c, out with
          | some c, some d => some (mkAnd c d)
          | some c, none => some c
          | none, d => d
      return out
    note s!"NO DEFINITION for {← ppExpr F}"
    return none

/-- All types with a definition that occur in `F`. -/
partial def types (ps : Array (Name × Expr × Expr)) (F : Expr) (seen : Array Expr) : MetaM (Array Expr) := do
  let F ← norm F
  if F.isConstOf ``Int || F.isConstOf ``Nat || F.isConstOf ``Bool || F.isForall then return seen
  if seen.contains F then return seen
  let .const n us := F.getAppFn | return seen
  let some (.inductInfo I) := (← getEnv).find? n | return seen
  let args := F.getAppArgs
  let mut seen := seen.push F
  for c in I.ctors do
    let t ← instantiateForall (← instantiateTypeLevelParams ((← getEnv).find? c |>.get!).toConstantVal us) (args.extract 0 I.numParams)
    seen ← forallTelescope t fun xs _ => do
      let mut s := seen
      for x in xs do s ← types ps (← inferType x) s
      return s
  return seen

/-- The parts of a conjunction, after unfolding. -/
partial def parts (h : Expr) : MetaM (Array Expr) := do
  let t ← whnf (← inferType h)
  match t.getAppFnArgs with
  | (``And, #[_, _]) => return #[h] ++ (← parts (← mkAppM ``And.left #[h])) ++ (← parts (← mkAppM ``And.right #[h]))
  | _ => return #[h]

/-- A proof of `G` from the hypotheses, by matching, else by `solve_by_elim`. -/
partial def prove (hs : Array Expr) (G : Expr) : TermElabM (Option Expr) := do
  for h in hs do
    if ← withReducible <| withNewMCtxDepth (isDefEq (← inferType h) G) then return some h
  for h in hs do
    let t ← inferType h
    if t.getAppFn == G.getAppFn && t.getAppNumArgs == G.getAppNumArgs then
      if ← withNewMCtxDepth (isDefEq t G) then return some h
  if let (``And, #[a, b]) := G.getAppFnArgs then
    let some x ← prove hs a | return none
    let some y ← prove hs b | return none
    return some (← mkAppM ``And.intro #[x, y])
  try
    let m ← mkFreshExprMVar G
    let mut g := m.mvarId!
    for h in hs do
      let (_, g') ← (← g.assert `h (← inferType h) h).intro1P
      g := g'
    let left ← Tactic.run g (do evalTactic (← `(tactic| (intros; subst_vars; first | solve_by_elim | (apply opt_iff.2; intros; solve_by_elim) | (simp_all; done) | aesop))))
    let e ← instantiateMVars m
    check e
    if left.isEmpty && !e.hasSorry && !e.hasExprMVar then return some e else return none
  catch _ => return none

/-- For each type with a definition `P`, each constructor and each field: `P B (c x₁ … xₖ) → need xⱼ`, proved or not. -/
def survey (root : Expr) (expected : Array String) : TermElabM Unit := withLocalDeclD `C (Lean.mkConst ``Nat) fun C => do
  let ps ← preds C
  logInfo m!"{ps.size} definitions"
  let mut other : Array String := #[]
  let mut used : Array Name := #[]
  let ts ← types ps root #[]
  let mut lines : Array String := #[]
  let mut good : Nat := 0
  let mut nums : Nat := 0
  let mut bad : Array String := #[]
  for F in ts do
    let mut hit := none
    for (p, T, P) in ps do if hit.isNone then if ← isDefEq T F then hit := some (p, P)
    let nm := toString (← ppExpr F)
    let nm := if nm.length > 70 then (nm.take 70).toString ++ "…" else nm
    let some (p, P) := hit | other := other.push nm; continue
    used := used.push p
    let .const n us := F.getAppFn | continue
    let some (.inductInfo I) := (← getEnv).find? n | continue
    for c in I.ctors do
      let t ← instantiateForall (← instantiateTypeLevelParams ((← getEnv).find? c |>.get!).toConstantVal us) (F.getAppArgs.extract 0 I.numParams)
      let res ← forallTelescope t fun xs _ => withLocalDeclD `B (Lean.mkConst ``Int) fun B => do
        let v := mkAppN (mkAppN (.const c us) (F.getAppArgs.extract 0 I.numParams)) xs
        let mut row := #[]
        let mut g := 0
        let mut k := 0
        let mut open_ : Array String := #[]
        for x in xs do
          let notes ← IO.mkRef (#[] : Array String)
          let G ← need ps B x (← inferType x) (fun s => notes.modify (·.push s))
          let f := toString (← x.fvarId!.getUserName)
          let ns ← notes.get
          let s := if ns.isEmpty then "" else s!" ({", ".intercalate ns.toList})"
          match G with
          | none => row := row.push s!"{f} —{s}"
          | some G =>
            k := k + 1
            let pr ← withLocalDeclD `h (mkApp2 P B v).headBeta fun h => do
              match ← prove (← parts h) G with
              | some e => let e ← mkLambdaFVars #[h] e; check e; return !e.hasSorry
              | none => return false
            if pr then g := g + 1; row := row.push s!"{f} ok{s}" else row := row.push s!"{f} **NOT PROVED**{s}"; open_ := open_.push f
            if !ns.isEmpty && ns.any (fun s => (s.splitOn "FUNCTION").length > 1 || (s.splitOn "NO DEFINITION").length > 1) then open_ := open_.push f
          if G.isNone && ns.any (fun s => (s.splitOn "FUNCTION").length > 1 || (s.splitOn "NO DEFINITION").length > 1) then open_ := open_.push f
        return (row, g, k, open_)
      good := good + res.2.1; nums := nums + res.2.2.1
      bad := bad ++ res.2.2.2.map fun f => s!"{p.componentsRev.head!}.{f}"
      lines := lines.push s!"{p.componentsRev.head!} | {c.componentsRev.head!}: {", ".intercalate res.1.toList}"
  logInfo m!"{ts.size} types, {used.size} with a definition; definitions not used: {(ps.map (·.1)).filter (!used.contains ·)}; fields with numbers: {nums}, proved: {good}\n{"\n".intercalate lines.toList}\nwithout a definition: {"; ".intercalate other.toList}"
  logInfo m!"left: {bad}"
  unless bad == expected do throwError "the fields that are left are not the expected ones: {bad}"

set_option maxHeartbeats 8000000 in
run_cmd liftTermElabM do
  let T ← elabType (← `(Space.State (Slow.Chain BlockT)))
  survey T #["stateP.budget", "chainP.E", "strip.p", "strip.q", "workP.unpaid", "orderP.unpaid"]

/-! ### What is left

`unpaid` is the count of the steps that are not paid. The budgets have the bound `C`: -/

example {B : ℤ} {C : ℕ} {W : Space.State (Slow.Chain BlockT)} (h : P.stateP B C W) : W.budget ≤ C := h.2.1

example {B : ℤ} {C : ℕ} {g : Slow.Chain BlockT} (h : P.chainP B C g) : g.E ≤ C := h.2.1

/-! `strip.p`, `strip.q` are the two functions in the state. The condition is about the numbers that they have captured: -/

example {B A : ℤ} {S : K6.Strip CellSum} (h : Nums.strip B A S) : Nums.eye B S.p ∧ Nums.eye B S.q := ⟨h.2.2.2.1, h.2.2.2.2.1⟩

end DynLIS.CubeOuter.SizeFields
