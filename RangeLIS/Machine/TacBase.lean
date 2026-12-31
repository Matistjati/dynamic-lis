import RangeLIS.Machine.Arith

/-!
# The translator, 1: what it knows, types, constants

How a type is stored is found by its head, from the declarations with the label `cert_ty`. A function is stored with two constants `k`, `K`; a
type that contains functions has parameters `fk fK` for them, `gk gK` for the functions that these take as arguments, and `jk gK` for
those that the latter take.

The constants of a definition are found last: while its proof is built they are unknown (`fresh`), and every use leaves a goal `r ≤ X`. In the end
each is the maximum of what it must exceed (`settleAll`).
-/

set_option autoImplicit false

open Lean Meta Elab Command

namespace RangeLIS.Machine.Tr

initialize registerTraceClass `machine

/-- Options for the translator; the types of large states need large instances. -/
def options (o : Options) : Options :=
  ((o.set `backward.isDefEq.respectTransparency false).set `synthInstance.maxSize 100000).set `synthInstance.maxHeartbeats 2000000

/-- The last type that was met and is not known: for `encode` on demand. -/
initialize missing : IO.Ref (Option Name) ← IO.mkRef none
/-- The type of a domain that is not determined and for which the certificate needs one more parameter; the name says where it comes from. -/
initialize needFloat : IO.Ref (Option (Name × Expr)) ← IO.mkRef none
/-- Domains of functions in an argument that must be these: `none` for `True`, else the domain with this name. -/
initialize needFix : IO.Ref (Array (Name × Option Name)) ← IO.mkRef #[]
/-- One line for each translated definition. -/
initialize stats : IO.Ref (Array String) ← IO.mkRef #[]
/-- Definitions whose translation has failed: not tried again. -/
initialize failed : IO.Ref NameSet ← IO.mkRef {}
/-- The environment after the last definition that was finished: kept when something is tried again. -/
initialize goodEnv : IO.Ref (Option Environment) ← IO.mkRef none

/-- Arguments `f.x` whose operations get functions with other constants than those that the result of `f` gets: the operations of the level below are
given functions that call the functions given to the level above. -/
initialize ownGroup : IO.Ref NameSet ← IO.mkRef {}

/-- Fields `T.x` of records whose operations are given functions that call functions kept in the state of another field: they get `jk` for `gk`. -/
initialize highFields : IO.Ref NameSet ← IO.mkRef {}

/-- Definitions whose arguments and results are states that keep functions: these are known for the largest budget, as in a record of operations. -/
initialize keepers : IO.Ref NameSet ← IO.mkRef {}

/-- The function that is being translated, if it is recursive. `hyp`: it may be called with a smaller budget. -/
structure Self where
  fn : Name
  hyp : Expr
  top : Expr
  s : Expr

structure Ctx where
  rules : Std.HashMap Name (Array Name)
  tys : Std.HashMap Name Name
  σ : Expr
  tyVars : Array (Expr × Expr) := #[]
  /-- what is translated -/
  fn : Name := .anonymous
  self : Option Self := none
  /-- the context without the arguments that are computed: constants must not depend on them -/
  small : LocalContext × LocalInstances := ({}, #[])
  /-- the constant for `Later` -/
  lK : Expr
  /-- `lK` is a parameter -/
  later : Bool := true
  /-- the constants of the functions that are given to functions, if the arguments or the result have such -/
  g : Option (Expr × Expr) := none
  /-- the first constant of the functions that such functions are given -/
  h : Option Expr := none
  /-- the arguments that contain functions are taken as they are for the largest budget -/
  frozen : Bool := false
  /-- the context without what is met on the way, and the arguments -/
  base : LocalContext × LocalInstances := ({}, #[])
  args : Array Expr := #[]
  /-- the arguments of the whole theorem -/
  args₀ : Array Expr := #[]
  /-- what is in the context of the whole theorem: no condition speaks of it, except of `args` -/
  top : LocalContext := {}
  /-- the arguments under which a type is made, and the context without them: a domain may depend on them -/
  under : Option (LocalContext × LocalInstances × Array Expr) := none
  /-- domains in the arguments that are known (`needFix`) -/
  fixes : Array (Name × Option Name) := #[]
  /-- a type is made for a part of a state: its domains depend on nothing on the way -/
  kept : Bool := false
  /-- `h : σ.Room R`; the number `R` is found like the constants -/
  room : Option (Expr × Expr) := none
  /-- domains that nothing here determines: they become parameters of the certificate -/
  floats : Array (Name × Expr) := #[]
  /-- conditions that speak of domains that are not determined yet are kept for the end -/
  delay : Bool := false
  /-- translate a definition that has no certificate yet -/
  demand : Name → MetaM Unit

/-- Something that is kept for the end: a condition (`self`: about a recursive call), or the domain `D xs` of a `fun` whose body has such
conditions. `c` is what was known outside, `g` the goal for the body. -/
inductive Wait where
  | side (g : MVarId) (c : Ctx) (self : Bool)
  | dom (g D : MVarId) (xs : Array Expr) (h : FVarId) (c : Ctx) (sides : Array MVarId) (rest : List Wait)

structure Open where
  wait : Array Wait := #[]
  /-- `r ≤ X`, `σ.Slow r` -/
  goals : Array MVarId := #[]
  /-- constants that are not known yet -/
  fresh : Array Expr := #[]
  /-- side conditions: `?h : ∀ locals, P` -/
  sides : Array MVarId := #[]
  /-- constants that may be taken from what is used first -/
  soft : Array Expr := #[]
  /-- domains of functions that were made here; `true`: of a function that is given to one -/
  doms : Array (Expr × Bool) := #[]
  /-- how many domains without a name have become parameters -/
  used : Nat := 0
  /-- as `Ctx.g` and `Ctx.h`, chosen here -/
  g : Option (Expr × Expr) := none
  h : Option Expr := none
  /-- as `Ctx.lK`, if that is not a parameter -/
  l : Option Expr := none

abbrev M := ReaderT Ctx (StateRefT Open MetaM)

def push (g : MVarId) : M Unit := modify fun s => { s with goals := s.goals.push g }

/-- A new constant that does not depend on the arguments. `free`: the unifier may choose it. -/
def freshNat (free := false) : M Expr := do
  let (l, i) := (← read).small
  if free then
    let x ← withLCtx l i (mkFreshExprMVar (mkConst ``Nat))
    modify fun s => { s with soft := s.soft.push x }
    return x
  let x ← withLCtx l i do mkFreshExprSyntheticOpaqueMVar (mkConst ``Nat)
  modify fun s => { s with fresh := s.fresh.push x }
  return x

/-- The key of a term: its head; for a test also the head of the proposition. -/
def keyOf (e : Expr) : Option Name := do
  let e := e.consumeMData
  let c ← e.getAppFn.constName?
  if c == ``Decidable.decide then
    let p := (← e.getAppArgs[0]?).consumeMData
    let q ← p.getAppFn.constName?
    return `decide ++ q
  return c

def certOf (t : Expr) : Option (Array Expr) := if t.isAppOfArity ``Cert 9 then some t.getAppArgs else none

def readRules : MetaM (Std.HashMap Name (Array Name)) := do
  let mut m : Std.HashMap Name (Array Name) := {}
  for r in ← labelled `cert do
    let k ← forallTelescope (← getConstInfo r).type fun _ b => do
      let some as := certOf b | throwError "{r} is not about Cert"
      let some k := keyOf as[5]! | throwError "{r}: no key"
      return k
    m := m.insert k ((m.getD k #[]).push r)
  return m

def readTys : MetaM (Std.HashMap Name Name) := do
  let mut m : Std.HashMap Name Name := {}
  for r in ← labelled `cert_ty do
    let some k ← forallTelescope (← getConstInfo r).type fun _ b => return b.appArg!.getAppFn.constName? | throwError "{r}: no type"
    m := m.insert k r
  return m

def constsG : M (Expr × Expr) := do
  if let some g := (← read).g then return g
  if let some g := (← get).g then return g
  let g := (← freshNat, ← freshNat)
  modify fun s => { s with g := some g }
  return g

def constsH : M (Expr × Expr) := do
  let (_, K) ← constsG
  if let some h := (← read).h then return (h, K)
  if let some h := (← get).h then return (h, K)
  let h ← freshNat
  modify fun s => { s with h := some h }
  return (h, K)

def constL : M Expr := do
  if (← read).later then return (← read).lK
  if let some l := (← get).l then return l
  let l ← freshNat
  modify fun s => { s with l := some l }
  return l

/-- The parameters `gk`, `gK`, `jk`. -/
def shared (u : Name) : M (Option Expr) := do
  match u with
  | `gk => return some (← constsG).1
  | `gK => return some (← constsG).2
  | `jk => return some (← constsH).1
  | _ => return none

/-- `soft`: they may be taken from what is used first. -/
def freshKs (soft := false) : M (Expr × Expr) := do
  if soft then return (← freshNat true, ← freshNat true)
  return (← freshNat, ← freshNat)

end RangeLIS.Machine.Tr
