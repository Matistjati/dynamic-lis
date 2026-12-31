import RangeLIS.PaperText.All
/-! Which definitions does a program compute? An argument of a call counts only if the called definition uses this parameter outside of types and proofs. -/
set_option linter.unusedVariables false
open Lean Meta Elab Command
namespace Demand

def isProject (env : Environment) (c : Name) : Bool := match env.getModuleIdxFor? c with
  | some i => (env.header.moduleNames[i.toNat]!).getRoot == `RangeLIS
  | none => env.contains c
def isModel (env : Environment) (c : Name) : Bool := match env.getModuleIdxFor? c with
  | some i => [`RangeLIS.CostModel, `RangeLIS.Corridor.Later].contains env.header.moduleNames[i.toNat]!
  | none => false

structure One where
  vars : FVarIdSet := {}
  consts : NameMap Name := {}   -- reached constant, with one context
abbrev W := StateRefT One MetaM

abbrev Dem := NameMap (Array Bool)

partial def walk (dem : Dem) (e : Expr) : W Unit := do
  let e := e.consumeMData
  match e with
  | .lit _ | .sort _ | .forallE .. => return
  | .bvar _ => return
  | .fvar x => modify fun s => { s with vars := s.vars.insert x }
  | .mvar _ => return
  | .lam .. =>
    if ← skip e then return
    lambdaTelescope e fun _ b => walk dem b
  | .letE n t v b _ =>
    withLetDecl n t v fun x => do
      walk dem (b.instantiate1 x)
      if (← get).vars.contains x.fvarId! then walk dem v
  | .proj _ _ b => walk dem b
  | .mdata _ b => walk dem b
  | .app .. | .const .. =>
    if ← skip e then return
    let f := e.getAppFn; let as := e.getAppArgs
    if f.isLambda then return ← walk dem (f.beta as)
    let some c := f.constName? | do walk dem f; for a in as do walk dem a
    let env ← getEnv
    let all := fun (k : Nat) => do for a in as.extract k as.size do walk dem a
    if let some p := env.getProjectionFnInfo? c then
      return ← all p.numParams
    match env.find? c with
    | some (.ctorInfo k) => all k.numParams
    | some (.recInfo r) => all r.numParams
    | some (.defnInfo d) =>
      if isCasesOnRecursor env c || isRecOnRecursor env c || isBRecOnRecursor env c then
        let some (.inductInfo i) := env.find? c.getPrefix | all 0
        return ← all i.numParams
      if (isProject env c && !isModel env c) || (← isMatcher c) then
        modify fun s => { s with consts := if s.consts.contains c then s.consts else s.consts.insert c .anonymous }
        let u := (dem.find? c).getD #[]
        for h : i in [0:as.size] do
          if i ≥ u.size || u[i]! then
            if i < (← arity d.value) then
              if i < u.size && u[i]! then walk dem as[i]!
            else walk dem as[i]!
      else
        modify fun s => { s with consts := if s.consts.contains c then s.consts else s.consts.insert c .anonymous }
        all 0
    | some (.thmInfo _) | some (.inductInfo _) => return
    | _ =>
      modify fun s => { s with consts := if s.consts.contains c then s.consts else s.consts.insert c .anonymous }
      all 0
where
  skip (e : Expr) : MetaM Bool := do
    let t ← whnf (← inferType e)
    if t.isSort then return true
    if ← isProof e then return true
    return ← isTypeFormerType t
  arity (v : Expr) : W Nat := return v.getNumHeadLambdas

def one (dem : Dem) (c : Name) : MetaM (Array Bool × List Name) := do
  let some (.defnInfo d) := (← getEnv).find? c | return (#[], [])
  lambdaTelescope d.value fun xs b => do
    let ((), s) ← (walk dem b).run {}
    return (xs.map fun x => s.vars.contains x.fvarId!, s.consts.toList.map (·.1))

/-- All definitions that the programs `rs` compute, each with one that calls it. The numbers `nums` are not opened. -/
def reached (rs : Array Name) (nums : Array Name) : MetaM (NameMap Name) := do
  let env ← getEnv
  let mut dem : Dem := {}
  let mut via : NameMap Name := {}
  let mut order : Array Name := #[]
  for r in rs do
    unless env.contains r do throwError "no {r}"
    order := order.push r; via := via.insert r .anonymous
  let mut change := true
  while change do
    change := false
    let mut i := 0
    while _h : i < order.size do
      let c := order[i]
      i := i + 1
      let (u, cs) ← withTransparency .default <| one dem c
      if dem.find? c != some u then dem := dem.insert c u; change := true
      for x in cs do unless via.contains x do
        via := via.insert x c
        if !nums.contains x && (isProject env x && !isModel env x || (← isMatcher x)) then order := order.push x; change := true
  return via

/-- A number that is given to a program may depend on the parameters only: its arguments are numbers, records of numbers and proofs, and it is a number or a record of numbers. -/
def onlyParameters (g : Name) : MetaM Unit := do
  let env ← getEnv
  let some c := env.find? g | throwError "no {g}"
  let number := fun (t : Expr) => do return (← whnf t).isConstOf `Nat || (← isProp t)
  let numbers := fun (t : Expr) => do
    if ← number t then return true
    let .const k [] := (← whnf t).consumeMData | return false
    unless isStructure env k do return false
    forallTelescopeReducing (← inferType (.const (getStructureCtor env k).name [])) fun ys _ => ys.allM fun y => do number (← inferType y)
  let ok ← forallTelescopeReducing c.type fun xs b => do
    unless ← numbers b do return false
    xs.allM fun x => do numbers (← inferType x)
  unless ok do throwError "{g} depends on more than the parameters"

/-- Which of the definitions `ss` do the programs `rs` compute, and which of the numbers `gs` do they read? -/
elab "#computes " rs:ident* " : " ss:ident* " reading " gs:ident* : command => liftTermElabM do
  for g in gs do onlyParameters g.getId
  let via ← reached (rs.map (·.getId)) (gs.map (·.getId))
  let hit := (ss ++ gs).filterMap fun s => (via.find? s.getId).map fun v => s!"{s.getId} (from {v})"
  logInfo s!"{rs.size} programs, {via.size} definitions; computed: {hit.toList}"
end Demand
open Demand

/-! Self-test: `good` has a price in its type only, `bad`, `bad'` and `later` compute it. `reads` reads the budget, which is not opened. `budget` is no number that may be given.-/
namespace Mut
open RangeLIS RangeLIS.Steps RangeLIS.PaperText.Cube
structure Con (τ : ℕ) where
  run : ℕ → Steps ℕ
  ok : ∀ x, (run x).cost ≤ τ + 1
def con {τ : ℕ} (h : 1 ≤ τ) : Con τ := ⟨fun _ => tick >>= fun _ => pure 0, fun x => by simp⟩
def good (Y : ℕ) : Steps ℕ := (con (τ := lgY Y + 1) (Nat.le_add_left _ _)).run 5
def bad (Y : ℕ) : Steps ℕ := do tick; return lgY Y
def twice (τ : ℕ) : Steps ℕ := do tick; return 2 * τ
def bad' (Y : ℕ) : Steps ℕ := twice (lgY Y)
def later (Y : ℕ) : Steps (RangeLIS.Corridor.Later ℕ) := do tick; return .defer (do tick; return lgY Y)
def budget (l : List ℕ) (Y : ℕ) : ℕ := lgY Y + l.length
def pair (n : ℕ) : List ℕ × ℕ := ([n], n)
noncomputable def reads (c : Par) (Q : ℕ) : Steps ℕ := do tick; return cubeBudget c Q
end Mut
#computes Mut.good : RangeLIS.PaperText.Cube.lgY reading
#computes Mut.bad : RangeLIS.PaperText.Cube.lgY reading
#computes Mut.bad' : RangeLIS.PaperText.Cube.lgY reading
#computes Mut.later : RangeLIS.PaperText.Cube.lgY reading
#computes Mut.reads : RangeLIS.PaperText.Cube.lgY reading RangeLIS.PaperText.Cube.cubeBudget
/-- error: Mut.budget depends on more than the parameters -/
#guard_msgs in #computes Mut.good : RangeLIS.PaperText.Cube.lgY reading Mut.budget
/-- error: Mut.pair depends on more than the parameters -/
#guard_msgs in #computes Mut.good : RangeLIS.PaperText.Cube.lgY reading Mut.pair
