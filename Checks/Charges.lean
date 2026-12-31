module
/- `scripts/check.sh` runs this file without its first line. It reads proofs, and Lean does not allow that (or `#print axioms`) in a file that
begins with `module`. The line is there because every file of a project for the Palomar registry must have it. -/
public import RangeLIS

/-!
# What the counted algorithms do without saying so

**This program finds mistakes.** It is no protection against somebody who wants to deceive: three rounds of attacks each found ways around it, and
with meta code there are always more.

`COST_MODEL.md` explains the unit. Two parts, both computed from the compiled definitions.

**1. Shared cost model.** Checked is every definition of the library that returns `Steps` (`RangeLIS/CostModel.lean`), `Tally`, or a structure of
counted operations, in whatever form and under whatever name, with everything that it calls. A body is read as a typed term. Types, their indices,
proofs and termination measures are never computed and are skipped. For everything else **only what is on a list is allowed**:
* *Library functions*: those of `freeExact`, by exact name. So a loop written as `for`, `f^[n]` or `∀ i < n` is rejected.
* *`Steps`, `Tally`, `Later`*: only the names in `modelFree`. No field, constructor, case split, `sizeOf` or instance of the author, also not through
  another structure. `Steps.ofPair` only on a call of a function in `ownCount`.
* *Constructors, fields and case splits*: those of the types in `dataTypes`, of the project, and of propositions. Not from `List` to `Array` or back.
* *Axioms*: none that gives data (`Classical.choice`, `Quot.sound` in proofs are fine).
* *Recursion*: only as the whole body of a definition with counted results, every case starting with `tick`. What it carries and what it gives must
  be data, so that no function is wrapped once more in every call. Every type that is given to a function must be a type of data, also if the
  function is a pass, `bind`, a variable, a `fun` or a field, because it may be a recursion for any type.
* *Data* (results, states, what a recursion carries): a type that reduces to one of `dataTypes`, to `Later`, or to a type of the project all of
  whose fields are data. No function, also not a counted one, no type, no class, no `Steps`, and nothing that does not reduce, except `families`.
  The state type of a structure of operations must be given.
* *Arguments*: data, types, proofs, counted functions of such arguments, and structures of these. No class and no function without a count,
  except a table with a finite index (`tables`).

Exceptions are in the lists `accepted`, `dispatch`, `families`, `tables` and `keepers`. They are printed with their reasons and with the definitions
that need them. What is allowed to one definition is allowed to the parts that the compiler makes from it (`partOf`), not to every name that begins
like it. The rejected examples at the end show that each rule works.

**What no rule sees**, and a reader has to check:
* an array that is used again after a write (`unseenCopy`);
* a `Later` that is used again in its old state, although on a real machine its first use has changed it (`unseenAgain`), or somebody else who writes
  to what deferred work reads: the definitions that use `defer` and `work` are printed;
* numbers longer than `O(1)` words (`unseenBig`);
* an input that already holds the answer, such as a number `h` with a proof of `h = l.length` (`unseenHint`, `unseenProof`): compare the arguments with the problem;
* who makes a `Tape`. It is given, and no step of the program that reads it pays for it. In `Headline.cubePrep` the steps for the random bits do.
  In the same way a statement can hand over other things ready made: those about `R2` (`PivotAlg.Rates`) give the sample of pivots as a sorted list;
* the marks `plain` and `trees` of `Tally`: they only say which steps make nodes of trees, and they can be wrong (`unseenNodes`). Only the statements
  about memory depend on them;
* meta code, which can put anything into the environment. `scripts/check.sh` refuses it in the sources of the library;
* the size of the constant behind one step. A program that does not recurse needs no `tick` of its own for a constant number of operations;
* whether a theorem is about a checked program. The proof of "there is a program" can contain any program, and a statement for all programs with some
  property can be about none in the model. So the theorems of `RangeLIS/Headline` are read with all definitions in their statements, and printed are
  the programs that they name and whose bodies have been checked, those that take operations as arguments, the theorems about all or about some
  programs, what stands around the programs in the statements (it should only make the input, run the program and add up steps), the theorems about
  which nothing else is printed (they should be about the problem only), and proofs that are not declared as theorems;
* that the definitions under "not checked" are specifications: they use counted computations but return none.

**2. Older counted algorithms** return `value × steps`, and each header says what is charged. For each of them the library functions outside
`freeRoots` and `freeNames` are printed with the definitions that use them, to be compared with the charges.
-/

open Lean Meta Elab Command

namespace Charges

/-! ### Part 1: what is allowed -/

/-- The types that carry a count. An algorithm may use them only through `modelFree`. -/
def counters : List Name := [`RangeLIS.Steps, `RangeLIS.Tally]

/-- The files of the cost model. Their definitions make steps by hand and are read, not checked; so are the operations of `Tally` in
`NlognDefs.lean` (`instMonad`, `plain`, `trees`, `forget`). -/
def modelFiles : List Name := [`RangeLIS.CostModel, `RangeLIS.Corridor.Later]

/-- What an algorithm may use of the cost model. Everything else that belongs to `Steps`, `Tally` or `Later` (fields, constructor, case split,
`sizeOf`, what the compiler makes) is forbidden. `Tally` (`NlognDefs.lean`) is `Steps` with a second counter beside it. -/
def modelFree : List Name :=
  [`RangeLIS.Steps, `RangeLIS.Steps.instMonad, `RangeLIS.Steps.tick, `RangeLIS.Steps.ofPair, `RangeLIS.Steps.lenL, `RangeLIS.Steps.mapL,
   `RangeLIS.Steps.filterL, `RangeLIS.Steps.appendL, `RangeLIS.Steps.takeL, `RangeLIS.Steps.dropL, `RangeLIS.Steps.replicateL,
   `RangeLIS.Steps.toArrayL, `RangeLIS.Steps.writeA, `RangeLIS.Steps.traverseL,
   `RangeLIS.Corridor.Later, `RangeLIS.Corridor.Later.defer, `RangeLIS.Corridor.Later.work, `RangeLIS.Corridor.Later.take?,
   `RangeLIS.Tally, `RangeLIS.Tally.instMonad, `RangeLIS.Tally.plain, `RangeLIS.Tally.trees, `RangeLIS.Tally.forget]

/-- The library functions a counted definition may use, by exact name. Each is constant-time. Fields of classes are free too, since the instance
that they are applied to must be on this list or is checked itself. -/
def freeExact : List Name :=
  [`Unit.unit, `ite, `dite, `id, `Nat.cast, `Option.getD, `Option.map, `Option.isSome, `Array.size, `Array.getD,
   `Array.instGetElem?NatLtSize, `List.head?, `List.isEmpty, `toLex, `ofLex,
   `instOfNat, `instOfNatNat, `instNatCastInt, `instHAdd, `instHSub, `instHMul, `instHDiv, `instHMod, `instAddNat,
   `instSubNat, `instMulNat, `Nat.instDiv, `Nat.instMod, `instMinNat, `Nat.instMax, `instLTNat, `instLENat, `Nat.decLt,
   `Nat.decLe, `instDecidableEqNat, `instDecidableEqBool, `instDecidableAnd, `instDecidableOr, `instDecidableNot,
   `Int.instNegInt, `Int.instLTInt, `Int.instLEInt, `Int.decLt, `Int.instLinearOrder, `Prod.Lex.instLT, `Prod.Lex.instLE,
   `Prod.Lex.instLinearOrder, `Equiv.instEquivLike, `EquivLike.toFunLike,
   -- integers: arithmetic, comparisons
   `Int.instAdd, `Int.instSub, `Int.instMul, `Int.instDiv, `Int.instMin, `Int.instMax, `Int.decLe,
   `Int.instDecidableEq, `Int.instPreorder, `instLatticeInt, `Int.toNat,
   -- one test
   `Option.isNone, `Bool.and, `Bool.not,
   -- an integer or `⊤`, `⊥`: constructors, comparison, `min`, `max`, `+`
   `WithTop.some, `WithTop.top, `WithTop.instPreorder, `WithTop.decidableLE, `WithTop.semilatticeInf, `WithBot.some,
   `WithBot.bot, `WithBot.instPreorder, `WithBot.decidableLT, `WithBot.semilatticeSup, `WithBot.add,
   `SemilatticeInf.toMin, `SemilatticeSup.toMax, `Lattice.toSemilatticeInf,
   -- weight-balanced trees: the stored size, one rotation (none of them recurses)
   `Ordnode.size, `Ordnode.balanceL, `Ordnode.balanceR]

/-- The library types of which a state, a result or an argument may be made. `PUnit` is `Unit`, `PSigma` packs arguments. -/
def dataTypes : List Name := [`Nat, `Int, `Bool, `PUnit, `List, `Array, `Option, `Prod, `Fin, `Subtype, `PSigma, `Ordnode]

/-- **Given tables**: functions that a counted definition may take as an argument although they are not counted, with the reason. They may not be
stored. The definitions that take one are printed. -/
def tables : List (Name × String) :=
  [(`DirectLIS.Tape, "the table of random ranks: it is given with the input, and reading one of its numbers is reading one array cell")]

/-- **Stored readers**: structures that may keep counted functions in a state, with the one operation that receives them, and the reason. What is
checked: a stored function is an argument of that operation or is copied from an old state, and whoever calls the operation gives it functions that
contain nothing but numbers, lists, arrays and the like (no function, no state of unknown type). So stored functions cannot pile up. -/
def keepers : List (Name × Name × String) :=
  [(`DynLIS.CubeBlock.K6.Strip, `DynLIS.CubeBlock.StripOps.build,
    "a strip keeps how the two cuts at its sides are read: a pointer to code and to persistent data; contains no function, so nothing piles up")]

/-- **Types that recurse**: the only types that need not reduce to one of `dataTypes` or to a type of the project. They are checked by induction. -/
def families : List (Name × String) :=
  [(`RangeLIS.Corridor.Alg.Body, "what is below a block of height `j`: a list of the blocks of height `j - 1` with what is below them")]

/-- The only functions of the older form that may be used with their own count. Each has a proved cost bound, and for each
`RangeLIS/Charges/Static.lean` proves that the same function written with `tick` takes at most a constant factor more steps. (`ant d` makes
the number `2 ^ d` in every call and does not count it. The version with `tick` is given it as a width and halves it, so somebody makes it once.) -/
def ownCount : List Name := [`RangeLIS.msort, `RangeLIS.bsearch, `RangeLIS.sKernel, `RangeLIS.ant, `RangeLIS.t12Pi, `RangeLIS.KP.pBuild, `RangeLIS.KP.pQuery]

/-- **Accepted**: a function that is not constant-time, in one definition, which only the definitions of the third part may call (`[]`: any). -/
def accepted : List (Name × Name × List Name × String) :=
  [(`DynLIS.CubeOuter.O6.fuelOf, `Nat.log, [`DynLIS.CubeOuter.kitAt],
     "one number made from the parameters T, M, R and c of the run. The code computes it again in every call; a machine computes it once, in log M \
steps, and keeps it")]

/-- Plain functions that may recurse, because they only choose which counted procedures are called; with the definitions that may call them. What they
call is checked like everything else. -/
def dispatch : List (Name × List Name × String) :=
  [(`RangeLIS.Corridor.Alg.ops, [`RangeLIS.Corridor.Alg.rootPair],
     "`ops n j` is the record of the four procedures of a block of height `j`, made from those of height `j - 1`, in `j + 1` constant steps that it \
does not charge. It is called once for a query with changes, and then `put` has already ticked at each of the `j + 2` heights, so they are paid for \
up to a constant factor")]

/-! ### Part 1: types -/

def moduleOf (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!).getD env.mainModule

def isProject (env : Environment) (n : Name) : Bool :=
  env.contains n && ((moduleOf env n).getRoot == `RangeLIS || moduleOf env n == env.mainModule)

/-- The type `Steps`, `Tally` or `Later` to which the constant `x` belongs, if there is one. -/
def sealedBy (env : Environment) (x : Name) : Option Name :=
  if let some t := counters.find? fun t => t.isPrefixOf x && moduleOf env x == moduleOf env t then some t
  else if moduleOf env x == `RangeLIS.CostModel then some `RangeLIS.Steps
  else if moduleOf env x == `RangeLIS.Corridor.Later then some `RangeLIS.Corridor.Later
  else none

/-- The body of a definition. What is `unsafe` or made for `partial` has none here: no theorem can speak about it. -/
def bodyOf (env : Environment) (n : Name) : Option Expr :=
  match env.find? n with
  | some (.defnInfo d) => if d.safety == .safe then some d.value else none
  | some (.opaqueInfo d) => some d.value
  | _ => none

/-- The names that the compiler gives to the parts of a definition, and those that it numbers (`match_1`, `match_1_3`). Nothing else is a part. -/
def partNames : List String := ["_f", "_unary", "_mutual", "_sunfold", "_unsafe_rec", "_default", "_flat_ctor", "_sizeOf_inst"]
def numberedParts : List String := ["match", "_sparseCasesOn", "_aux", "_sizeOf"]

def isPartName (s : String) : Bool :=
  partNames.contains s || numberedParts.any fun p => (p ++ "_").isPrefixOf s && (s.drop (p.length + 1)).all fun c => c.isDigit || c == '_'

/-- The definition of which `n` is a part, by its name. Only for what is printed, and to group. -/
def owner (env : Environment) (n : Name) : Name := match n with
  | .str p s => if isPartName s && env.contains p && moduleOf env p == moduleOf env n then owner env p else n
  | _ => n

/-- The constants of a term, without the structures of `x.1` and the types of bound variables. -/
partial def constants (e : Expr) (acc : NameSet := {}) : NameSet := match e with
  | .const c _ => acc.insert c
  | .app f a => constants a (constants f acc)
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => constants b acc
  | .forallE _ t b _ => constants b (constants t acc)
  | .letE _ _ v b _ => constants b (constants v acc)
  | _ => acc

/-- Is `n` a part of a definition that the compiler makes and that the definition calls? Its arguments are those of the definition, packed or with
the results of the recursion, and are checked there. -/
def madeBy (env : Environment) (n : Name) : Bool := match n with
  | .str p s => ["_f", "_unary", "_mutual"].contains s && (((bodyOf env p).map fun e => (constants e).contains n).getD false || madeBy env p)
  | _ => false

/-- Is `n` the definition `d` itself, or a part of it? What is allowed to `d` alone is allowed to these and to nothing else. -/
def partOf (env : Environment) (n d : Name) : Bool := n == d || match n with
  | .str p s => partOf env p d && (madeBy env n ||
      (s == "_sunfold" && moduleOf env n == moduleOf env p && (env.find? n).map (·.type) == (env.find? p).map (·.type)))
  | _ => false

/-- A name as it is written: private definitions carry the name of their file inside. -/
def shown (n : Name) : Name := (privateToUserName? n).getD n

/-- Is `t` the type of types, or of families of types? -/
def typeFormer (t : Expr) : MetaM Bool := withTransparency .all do forallTelescopeReducing t fun _ b => return (← whnf b).isSort

/-- The variable of a stuck term such as `x`, `x.1`, `x.St`, `x y`. -/
partial def headVar? (t : Expr) : MetaM (Option Expr) := do
  let t := t.consumeMData
  match t.getAppFn with
  | .fvar x => return some (.fvar x)
  | .proj _ _ b => headVar? b
  | .const c _ =>
    let some i := (← getEnv).getProjectionFnInfo? c | return none
    let some b := t.getAppArgs[i.numParams]? | return none
    headVar? b
  | _ => return none

/-- Is the stuck term `t` a field `x.St` of a structure of the project? Its value was checked where the structure was made. -/
def ofProject (t : Expr) : MetaM Bool := do
  let env ← getEnv
  match t.consumeMData.getAppFn with
  | .proj s _ _ => return isProject env s
  | .const c _ => return (env.getProjectionFnInfo? c).isSome && isProject env c
  | _ => return false

/-- What to do with a type that is a variable: allowed for an argument of a definition (the actual type is checked where the definition is
used); forbidden for the state hidden in a structure of operations. `strict`: forbidden, and stored readers (`keepers`) too. -/
inductive Vars where
  | free | hidden | strict
  deriving BEq

/-- If `t` is a type of counted computations: the type of the result. -/
def countedResult? (t : Expr) : MetaM (Option Expr) := withTransparency .all do
  let t := (← whnf t).consumeMData
  if (counters.any fun c => t.getAppFn.isConstOf c) then return t.getAppArgs[0]? else return none

/-- Functions that give counted computations. -/
def isReader (t : Expr) : MetaM Bool := withTransparency .all do
  unless (← whnf t).isForall do return false
  forallTelescopeReducing t fun _ b => return (← countedResult? b).isSome

/-- Why the values of type `t` are not plain data (`none` if they are): `t` is reduced completely, and must then be a library type of the list
`dataTypes` or a type of the project all of whose fields are data. No function of any kind, no type, no class, no `Steps`, and nothing that does not
reduce, except a type variable and the types of the list `families`. -/
partial def notData (t : Expr) (vars : Vars) (seen : IO.Ref (Std.HashSet Expr)) : MetaM (Option String) := withTransparency .all do
  if ← isProp t then return none
  let t := (← whnf t).consumeMData
  if t.isSort then return some "a type"
  if t.isForall then return some "a function"
  let env ← getEnv
  let as := t.getAppArgs
  if (← headVar? t).isSome then
    if vars == .strict || (vars == .hidden && !(← ofProject t)) then return some "a type that is an argument"
    return none
  let some c := t.getAppFn.constName? | return some "a type that does not reduce"
  if ← isMatcher c then return some "a type that does not reduce, a case split"
  if families.any (·.1 == c) && as.size == 1 then
    -- by induction: the type at `0`, and at `x + 1` if the one at `x` is data
    if (← seen.get).contains t.getAppFn then return none
    seen.modify (·.insert t.getAppFn)
    if let some why ← notData (mkApp t.getAppFn (mkNatLit 0)) vars seen then return some why
    return ← withLocalDeclD `x (mkConst `Nat) fun x => notData (mkApp t.getAppFn (mkNatAdd x (mkNatLit 1))) vars seen
  let some (.inductInfo i) := env.find? c | return some s!"a type that does not reduce, {c}"
  if vars == .strict && c == `RangeLIS.Corridor.Later then return some "work that is not paid"
  if dataTypes.contains c || c == `RangeLIS.Corridor.Later then
    for a in as do
      let ta ← inferType a
      if ← typeFormer ta then
        if let some why ← forallTelescopeReducing ta fun xs _ => notData (mkAppN a xs) vars seen then return some why
    return none
  if !isProject env c || isClass env c || (sealedBy env c).isSome then return some s!"{c}"
  let key := mkAppN t.getAppFn (as.extract 0 i.numParams)
  if (← seen.get).contains key then return none
  seen.modify (·.insert key)
  let keeps := vars != .strict && keepers.any (·.1 == c)
  for k in i.ctors do
    let kt ← inferType (mkAppN (.const k t.getAppFn.constLevels!) (as.extract 0 i.numParams))
    let why ← forallTelescopeReducing kt fun xs _ => do
      for x in xs do
        let tx ← inferType x
        if keeps && (← isReader tx) then continue
        if let some why ← notData tx vars seen then return some s!"{why} in {k}"
      return none
    if why.isSome then return why
  return none

/-- `notData` with a memory: what was accepted once is not looked at again. -/
def dataWhy (t : Expr) (vars : Vars) (memo : IO.Ref (Std.HashSet Expr)) : MetaM (Option String) := do
  if vars != .free then return ← notData t vars (← IO.mkRef {})
  if (← memo.get).contains t then return none
  let seen ← IO.mkRef (← memo.get)
  let r ← notData t vars seen
  if r.isNone then memo.set ((← seen.get).insert t)
  return r

/-! ### Part 1: one definition -/

/-- What has been found so far. `tables`: who takes which given table; `keepers`: who gives a function that is stored. -/
structure Report where
  bad : Array String := #[]
  counted : NameSet := {}
  later : NameSet := {}
  goesOn : NameSet := {}
  helpers : NameSet := {}
  tables : NameMap NameSet := {}
  keepers : NameMap NameSet := {}

structure Ctx where
  /-- the definition that is read -/
  me : Name
  memo : IO.Ref (Std.HashSet Expr)
  report : IO.Ref Report
  /-- the variables of an operation that receives functions to be stored -/
  given : IO.Ref (Array Expr)
  /-- case splits that have been read and are harmless -/
  clean : IO.Ref NameSet
  /-- the definitions that it calls -/
  next : IO.Ref (Array Name)

abbrev Walk := ReaderT Ctx MetaM

def fail (why : String) : Walk Unit := do
  let c ← read
  let s := s!"{shown (owner (← getEnv) c.me)}: {why}"
  c.report.modify fun r => if r.bad.contains s then r else { r with bad := r.bad.push s }

/-- A finite type of numbers: `Fin n`, `Bool`, `Unit`, and pairs of these. -/
partial def isIndex (t : Expr) : MetaM Bool := withTransparency .all do
  let t := (← whnf t).consumeMData
  let some c := t.getAppFn.constName? | return false
  if c == `Prod then return (← isIndex t.getAppArgs[0]!) && (← isIndex t.getAppArgs[1]!)
  return [`Bool, `PUnit, `Fin].contains c

/-- A structure of the project all of whose fields are counted functions. -/
def onlyOps (t : Expr) : MetaM Bool := withTransparency .all do
  let env ← getEnv
  let t := (← whnf t).consumeMData
  let some c := t.getAppFn.constName? | return false
  unless isProject env c && isStructure env c && !isClass env c && (sealedBy env c).isNone do return false
  let kt ← inferType (mkAppN (.const (getStructureCtor env c).name t.getAppFn.constLevels!) t.getAppArgs)
  forallTelescopeReducing kt fun xs _ => xs.allM fun x => do isReader (← inferType x)

/-- Why a counted definition may not take an argument of type `t`: it must be a type, a proof, data, a given table, a counted function of such
arguments, a function that gives a structure of these, or a structure or pair of all these. So no work can enter without its steps. -/
partial def notArg (t : Expr) (depth : ℕ := 0) : Walk (Option String) := do
  if depth > 20 then return some "a type that is too deep"
  if (← isProp t) || (← typeFormer t) then return none
  if let some c := t.consumeMData.getAppFn.constName? then
    if tables.any (·.1 == c) then
      for a in t.consumeMData.getAppArgs do
        if ← typeFormer (← inferType a) then unless ← isIndex a do return some "a table whose index is not finite"
      let me := owner (← getEnv) (← read).me
      (← read).report.modify fun r => { r with tables := r.tables.insert c (((r.tables.find? c).getD {}).insert me) }
      return none
  let some why ← dataWhy t .free (← read).memo | return none
  let t := (← withTransparency .all (whnf t)).consumeMData
  if t.isForall then
    return ← forallTelescopeReducing t fun xs b => do
      for x in xs do if let some why ← notArg (← inferType x) (depth + 1) then return some why
      if ← onlyOps b then return ← notArg b (depth + 1)
      let some r ← countedResult? b | return some "a function that is not counted"
      if let some why ← dataWhy r .free (← read).memo then return some s!"a function that gives {why}"
      return none
  if let some r ← countedResult? t then return ← dataWhy r .free (← read).memo
  let some c := t.getAppFn.constName? | return some why
  let env ← getEnv
  let some (.inductInfo i) := env.find? c | return some why
  unless c == `Prod || c == `Option || (isProject env c && isStructure env c && !isClass env c && (sealedBy env c).isNone) do return some why
  for k in i.ctors do
    let kt ← inferType (mkAppN (.const k t.getAppFn.constLevels!) (t.getAppArgs.extract 0 i.numParams))
    let why ← forallTelescopeReducing kt fun xs _ => do
      for x in xs do if let some why ← notArg (← inferType x) (depth + 1) then return some why
      return none
    if why.isSome then return why
  return none

/-- The recursions that the compiler writes: `brecOn` for structural ones, `WellFounded.fix` for those on a measure. -/
def isRecursor (c : Name) : Bool := match c with
  | .str p s => s == "rec" || s == "recOn" || s.startsWith "rec_" || s.startsWith "recOn_" || s.startsWith "brecOn" || s.startsWith "binductionOn" ||
      p == `WellFounded || p == `WellFounded.Nat || p == `Acc
  | _ => false

/-- An inductive type that contains itself. Its `rec` is a recursion; that of any other is a case split. -/
def recursive (env : Environment) (c : Name) : Bool := match env.find? c with
  | some (.inductInfo i) => i.isRec || i.isReflexive || i.all.length > 1
  | _ => true

/-- `I.rec` with these arguments is a case split: no case uses what the recursion gives. (The compiler writes some case splits like this.) -/
def splits (c : Name) (as : Array Expr) : MetaM Bool := do
  let some (.recInfo r) := (← getEnv).find? c | return false
  let first := r.numParams + r.numMotives
  if as.size < first + r.numMinors then return false
  -- the fields of each case, then the results of the recursion
  let sizes ← forallTelescope r.type fun xs _ => (xs.extract first (first + r.numMinors)).mapM fun x => do
    forallTelescope (← inferType x) fun ys _ => return ys.size
  for ((m, size), rule) in ((as.extract first (first + r.numMinors)).zip sizes).zip r.rules.toArray do
    let mut b := m.consumeMData
    for i in [0:size] do
      let .lam _ _ b' _ := b | return false
      if i ≥ rule.nfields && b'.hasLooseBVar 0 then return false
      b := b'
  return true

/-- `tick`, or `plain tick` in `Tally`, followed by something, in the monad of the cost model. -/
def startsWithTick (e : Expr) : MetaM Bool := do
  let as := e.getAppArgs
  unless e.isAppOf `Bind.bind && as.size == 6 do return false
  unless (← countedResult? (mkApp as[0]! as[2]!)).isSome do return false
  let official := [`Monad.toBind, `RangeLIS.Steps.instMonad, `RangeLIS.Tally.instMonad, as[0]!.constName]
  return !as[1]!.hasFVar && (constants as[1]!).toList.all official.contains &&
    (as[4]!.consumeMData.isConstOf `RangeLIS.Steps.tick ||
      (as[4]!.consumeMData.isAppOf `RangeLIS.Tally.plain && as[4]!.consumeMData.appArg!.consumeMData.isConstOf `RangeLIS.Steps.tick))

/-- Every case of a recursive function starts with `tick`: `e` is the body, or a case split with such bodies. -/
partial def ticksFirst (e : Expr) : MetaM Bool := do
  let e := e.consumeMData.headBeta
  match e with
  | .lam .. => lambdaTelescope e fun _ b => ticksFirst b
  | .letE _ _ v b _ => ticksFirst (b.instantiate1 v)
  | _ =>
    if ← startsWithTick e then return true
    let some c := e.getAppFn.constName? | return false
    if c == `PUnit.unit then return true
    let as := e.getAppArgs
    if let some m ← getMatcherInfo? c then
      return ← (as.extract m.getFirstAltPos (m.getFirstAltPos + m.numAlts)).allM ticksFirst
    if isCasesOnRecursor (← getEnv) c then
      let some (.inductInfo i) := (← getEnv).find? c.getPrefix | return false
      let first := i.numParams + 1 + i.numIndices + 1
      return ← (as.extract first (first + i.ctors.length)).allM ticksFirst
    return false

mutual

/-- Read a term as a computation. Proofs, types and families of types are never computed and are skipped. -/
partial def walk (e : Expr) : Walk Unit := do
  let e := e.consumeMData
  match e with
  | .lit _ | .fvar _ | .bvar _ | .sort _ | .forallE .. | .mvar _ => return
  | _ =>
  let te ← inferType e
  if (← isProp te) || (← typeFormer te) then return
  match e with
  | .lam n t b bi => withLocalDecl n bi t fun x => walk (b.instantiate1 x)
  | .letE n t v b _ =>
    if ← typeFormer t then return ← walk (b.instantiate1 v)
    walk v; withLetDecl n t v fun x => walk (b.instantiate1 x)
  | .proj s i b =>
    let env ← getEnv; let me := (← read).me
    if keepers.any fun k => k.2.1.getPrefix == s && k.2.1 != me && (getStructureFields env s)[i]? == some (Name.mkSimple k.2.1.getString!) then
      fail s!"takes {s} apart, which receives functions to be stored"
    if let some t := sealedBy (← getEnv) s then opened t
    else if s == `Array then fail "Array.toList is not charged"
    else unless ← known s do fail s!"looks into {s}"
    walk b
  | .const c _ => constant c #[] e
  | .app .. =>
    let f := e.getAppFn.consumeMData; let as := e.getAppArgs
    if let .const c _ := f then
      if c == `RangeLIS.Steps.ofPair && as.size == 2 then return ← ofOlder as[1]!
      constant c as e
      typeArgs (if ← isMatcher c then "a case split" else s!"{c}") as (← freeTypes c)
      let skip ← notComputed c
      for h : k in [0:as.size] do
        if k < skip then continue
        if ← receives c k then lambdaTelescope as[k] fun xs b => do
          (← read).given.modify (· ++ xs)
          walk b
        else walk as[k]
    else
      typeArgs "a function without a name" as
      walk f
      for a in as do walk a
  | _ => return

/-- The parameters of a constructor, of a field and of a case split are not computed, only its other arguments. -/
partial def notComputed (c : Name) : Walk ℕ := do
  let env ← getEnv
  if let some (.ctorInfo k) := env.find? c then return k.numParams
  if let some p := env.getProjectionFnInfo? c then return p.numParams
  return 0

/-- Is argument `k` of the constructor `c` the operation that receives functions to be stored? -/
partial def receives (c : Name) (k : ℕ) : Walk Bool := do
  let env ← getEnv
  let some (.ctorInfo i) := env.find? c | return false
  return keepers.any fun (_, op, _) => op.getPrefix == i.induct && i.numParams ≤ k &&
    (getStructureFields env i.induct)[k - i.numParams]? == some (Name.mkSimple op.getString!)

/-- `c as` makes a value of a type that keeps functions: each of them is copied from an old value, or a variable of the operation that receives it. -/
partial def stores (s : Name) (params : ℕ) (as : Array Expr) (e : Expr) : Walk Unit := do
  let env ← getEnv
  if (← whnf (← inferType e)).isForall then fail s!"{s} without its fields"
  for h : k in [params:as.size] do
    let a := as[k].consumeMData
    if ← isReader (← inferType a) then
      let copied := match a with
        | .proj t i _ => t == s && i == k - params
        | _ => match a.getAppFn.constName? with
          | some f => a.getAppNumArgs == params + 1 && some f == ((getStructureFields env s)[k - params]?.map (s ++ ·))
          | none => false
      unless copied || (← (← read).given.get).contains a do fail s!"a new function is stored in {s}"

/-- A call of an operation that receives functions to be stored: they may contain only plain data. -/
partial def gives (s op : Name) (as : Array Expr) (e : Expr) : Walk Unit := do
  let me := owner (← getEnv) (← read).me
  if ← isReader (← inferType e) then return ← fail s!"{op}, which stores functions, without its arguments"
  (← read).report.modify fun r => { r with keepers := r.keepers.insert s (((r.keepers.find? s).getD {}).insert me) }
  for a in as do
    if ← isReader (← inferType a) then
      if let some why ← contains a #[] then fail s!"a function given to {op} contains {why}"

/-- The variable `x` of a term `x`, `x.1`, `x.f.g`, without further arguments. -/
partial def readOut? (e : Expr) : Walk (Option Expr) := do
  let e := e.consumeMData
  match e with
  | .fvar _ => return some e
  | .proj _ _ b => readOut? b
  | _ =>
    let some c := e.getAppFn.constName? | return none
    let some i := (← getEnv).getProjectionFnInfo? c | return none
    if i.fromClass || e.getAppNumArgs != i.numParams + 1 then return none
    readOut? e.appArg!

/-- What else than plain data the function `e` contains. Data that is read out of a variable counts as data. `mine`: the variables bound in `e`. -/
partial def contains (e : Expr) (mine : Array Expr) : Walk (Option String) := do
  let e := e.consumeMData
  let t ← inferType e
  if (← isProp t) || (← typeFormer t) then return none
  match e with
  | .lam n t b bi => withLocalDecl n bi t fun x => contains (b.instantiate1 x) (mine.push x)
  | .letE n t v b _ =>
    if ← typeFormer t then return ← contains (b.instantiate1 v) mine
    if let some why ← contains v mine then return some why
    withLetDecl n t v fun x => contains (b.instantiate1 x) (mine.push x)
  | .fvar _ => if mine.contains e then return none else dataWhy t .strict (← read).memo
  | _ =>
    if let some x ← readOut? e then
      if mine.contains x then return none
      return ← dataWhy t .strict (← read).memo
    for a in e.getAppArgs do if let some why ← contains a mine then return some why
    match e.getAppFn.consumeMData with
    | .const .. | .lit _ => return none
    | .proj _ _ b => contains b mine
    | f => if f == e then return none else contains f mine

/-- A constructor, field or case split of the type `s` is free: a type of the list or of the project, a class, a proposition. -/
partial def known (s : Name) : Walk Bool := do
  let env ← getEnv
  let some c := env.find? s | return false
  unless c matches .inductInfo _ do return false
  if dataTypes.contains s || s == `PProd || isProject env s || isClass env s then return true
  forallTelescopeReducing c.type fun _ b => return b.isProp

partial def opened (t : Name) : Walk Unit :=
  fail (if t == `RangeLIS.Corridor.Later then "looks into work that is not paid" else "drops the steps of a computation")

/-- `ofPair p`: `p` is a call of a function with a count of its own. -/
partial def ofOlder (p : Expr) : Walk Unit := do
  if let some g := p.getAppFn.constName? then
    (← read).report.modify fun r => { r with counted := r.counted.insert g }
    unless ownCount.contains g do fail s!"ofPair of {g}"
    typeArgs s!"{g}" p.getAppArgs
    for a in p.getAppArgs do walk a
  else fail "ofPair of a term that is not a call"; walk p

/-- The arguments of `c` that may be any type: the motive of a case split, the parameters of a class. The type of a choice (`ite`, `Option.getD`, …)
is seen by what is done with it. -/
partial def freeTypes (c : Name) : Walk (ℕ × ℕ) := do
  let env ← getEnv
  let some i := env.find? c | return (0, 0)
  if let some m ← getMatcherInfo? c then return (m.getMotivePos, m.getMotivePos + 1)
  if let some p := env.getProjectionFnInfo? c then return (0, if p.fromClass then p.numParams else 0)
  if isNoConfusion env c || freeExact.contains c then return (0, i.type.getNumHeadForalls)
  if let some (.recInfo r) := env.find? (c.getPrefix ++ `rec) then
    if isAuxRecursor env c || c.getString! == "rec" then return (r.numParams, r.numParams + r.numMotives)
  return (0, 0)

/-- Every type that is an argument of a function, also of a function without a name, must be data, except those between `free.1` and `free.2`: a
generic recursion could otherwise pile up functions. -/
partial def typeArgs (what : String) (as : Array Expr) (free : ℕ × ℕ := (0, 0)) : Walk Unit := do
  for a in as.extract 0 free.1 ++ as.extract free.2 as.size do
    let ta ← inferType a
    if (← typeFormer ta) && !(← isProp a) then
      let why ← forallTelescopeReducing ta fun xs b => do
        if b.isProp then return none else dataWhy (mkAppN a xs) .free (← read).memo
      if let some why := why then fail s!"{what} is used for {why}"

/-- A constant in a computation, with its arguments. `e` is the whole term. -/
partial def constant (c : Name) (as : Array Expr) (e : Expr) : Walk Unit := do
  let env ← getEnv
  let me := (← read).me
  if let some (s, op, _) := keepers.find? (·.2.1 == c) then gives s op as e
  if keepers.any fun k => k.2.1.getPrefix == c.getPrefix && isCasesOnRecursor env c then
    fail s!"takes {c.getPrefix} apart, which receives functions to be stored"
  if let some t := sealedBy env c then
    if modelFree.contains c then
      if c == `RangeLIS.Steps.ofPair then fail "ofPair of a term that is not a call"
      if c == `RangeLIS.Corridor.Later.defer then (← read).report.modify fun r => { r with later := r.later.insert (owner env me) }
      if c == `RangeLIS.Corridor.Later.work then (← read).report.modify fun r => { r with goesOn := r.goesOn.insert (owner env me) }
      return
    if c == t ++ `mk && t != `RangeLIS.Corridor.Later then return ← fail "steps made by hand"
    return ← opened t
  let some i := env.find? c | return
  match i with
  | .thmInfo _ | .inductInfo _ => return
  | .axiomInfo _ => fail s!"the axiom {c} gives data"
  | .quotInfo _ => fail s!"{c} is not charged"
  | .ctorInfo k =>
    if k.induct == `Array then fail "Array.mk is not charged"
    else unless ← known k.induct do fail s!"{c} is not charged"
    if keepers.any (·.1 == k.induct) then stores k.induct k.numParams as e
    -- a type in a field is a state that the type of the structure does not show
    for a in as.extract k.numParams as.size do
      if ← typeFormer (← inferType a) then unless ← isProp a do
        if let some why ← dataWhy a .hidden (← read).memo then
          fail (if why == "a type that is an argument" then s!"a state type that is an argument" else s!"the state stores {why}")
    if ← forallTelescopeReducing (← inferType e) fun xs _ => xs.anyM fun x => do typeFormer (← inferType x) then
      fail s!"{c} without its state type"
  | .recInfo _ =>
    if recursive env c.getPrefix && !(← splits c as) then fail s!"the recursion {c} inside a term"
    else unless c.getPrefix != `Array && (← known c.getPrefix) do fail s!"{c} is not charged"
  | .defnInfo _ | .opaqueInfo _ =>
    if isRecursor c then
      if isAuxRecursor env c && !recursive env c.getPrefix && c.getPrefix != `Array && (← known c.getPrefix) then return
      return ← fail s!"the recursion {c} inside a term"
    if isCasesOnRecursor env c || isNoConfusion env c then
      unless c.getPrefix != `Array && (← known c.getPrefix) do fail s!"{c} is not charged"
      return
    if ← isMatcher c then
      -- its body is read as a part of this definition
      unless (← (← read).clean.get).contains c do
        let bad := (← (← read).report.get).bad.size
        if let some v := bodyOf env c then walk v
        if (← (← read).report.get).bad.size == bad then (← read).clean.modify (·.insert c)
      return
    if let some p := env.getProjectionFnInfo? c then
      if c == `Array.toList then return ← fail s!"{c} is not charged"
      if p.fromClass then return
      if ← known c.getPrefix then return
    if isProject env c then
      if (bodyOf env c).isNone then return ← fail s!"{c} is unsafe"
      (← read).next.modify (·.push c)
      for (d, by_) in accepted.map (fun a => (a.1, a.2.2.1)) ++ dispatch.map fun a => (a.1, a.2.1) do
        if by_ != [] && partOf env c d && !partOf env me d && !by_.any (partOf env me) then fail s!"calls {d}, which is accepted in other places only"
    else if c == `Bind.bind || c == `Pure.pure then return
    else unless freeExact.contains c || (accepted.any fun a => partOf env me a.1 && a.2.1 == c) do fail s!"{c} is not charged"

end

/-- Does `n` return a counted result? Definitions are unfolded, whatever they are called. -/
def returnsSteps (n : Name) : MetaM Bool := do
  let some c := (← getEnv).find? n | return false
  withTransparency .all do forallTelescopeReducing c.type fun _ b => return (← countedResult? b).isSome

/-- The recursion of the definition itself. It must be the whole body. What changes from call to call, and what comes back, must be data: a function
that is wrapped once more in every call does unbounded work without a step. Every case must start with `tick`. Measures are never computed. -/
def recursion (c : Name) (as : Array Expr) : Walk Unit := do
  let env ← getEnv
  let me := (← read).me
  let nat := c == `WellFounded.Nat.fix; let wf := c == `WellFounded.fix
  let (motives, bodies, rest) ←
    if nat || wf then
      let k := if nat then 3 else 4
      pure (as.extract 1 2, as.extract k (k + 1), as.extract (k + 1) as.size)
    else
      let some (.recInfo r) := env.find? (c.getPrefix ++ `rec) | fail s!"the recursion {c}"; return
      let p := r.numParams; let q := r.numMotives; let f := p + q + r.numIndices + 1
      pure (as.extract p (p + q), as.extract f (f + q), as.extract (p + q) f ++ as.extract (f + q) as.size)
  -- the compiler gives the body a name of its own, `f._f`
  let bodies := bodies.map fun b => match b.getAppFn with
    | .const f us => match env.find? f with
      | some (.defnInfo d) => if partOf env f me then (d.value.instantiateLevelParams d.levelParams us).beta b.getAppArgs else b
      | _ => b
    | _ => b
  let mine := dispatch.any (partOf env me ·.1)
  unless mine do
    for m in motives do
      forallTelescopeReducing (← inferType m) fun ys _ => do
        withTransparency .all do forallTelescopeReducing (mkAppN m ys).headBeta fun xs b => do
          let b ← whnf b
          if b.isAppOf `PUnit then return
          for x in ys ++ xs do
            if let some why ← dataWhy (← inferType x) .free (← read).memo then fail s!"the recursion carries {why}"
          match ← countedResult? b with
          | none => fail "a plain function that recurses"
          | some r => if let some why ← dataWhy r .free (← read).memo then fail s!"the recursion gives {why}"
    if (← returnsSteps me) then for b in bodies do
      unless ← ticksFirst b do
        fail (if b.getUsedConstants.contains `RangeLIS.Steps.tick then "a case that does not start with tick" else "recurses without a tick")
  for b in bodies do walk b
  for a in rest do walk a

/-- Does the type or family of types `c` contain counted computations: `Steps`, `Tally`, or a structure of the project with such a field? -/
partial def carries (memo : IO.Ref (NameMap Bool)) (c : Name) : MetaM Bool := do
  if counters.contains c then return true
  if let some b := (← memo.get).find? c then return b
  memo.modify (·.insert c false)
  let env ← getEnv
  unless isProject env c do return false
  let some i := env.find? c | return false
  unless ← typeFormer i.type do return false
  let inside := fun (e : Expr) => (constants e).toList.anyM (carries memo)
  let r ← match i with
    | .inductInfo i => i.ctors.anyM fun k => do
        let some k := env.find? k | return false
        forallTelescopeReducing k.type fun xs _ => (xs.extract i.numParams xs.size).anyM fun x => do inside (← inferType x)
    | .defnInfo d => lambdaTelescope d.value fun _ b => inside b
    | _ => return false
  memo.modify (·.insert c r)
  return r

/-- The type `e` without the predicates of its subtypes. -/
partial def noPredicates (e : Expr) : Expr := e.replace fun
  | .app (.app (.const ``Subtype _) t) _ => some (noPredicates t)
  | _ => none

/-- Does `n` return a structure of counted operations, alone or as part of a result? Work in its fields is checked like a counted definition.
What is proved about a value is no part of it, if the value is plain data: `{P : Price // good program P}` gives two numbers. If a program calls such
a definition, it is checked like every plain function. If the value is not plain data the predicate counts, since it may be what says that the value
is a program (`Bad.subSigma`). -/
def returnsOps (memo : IO.Ref (NameMap Bool)) (n : Name) : MetaM Bool := do
  let some c := (← getEnv).find? n | return false
  withTransparency .all do forallTelescopeReducing c.type fun _ b => do
    let w ← whnf b
    if w.isSort || (← isProp b) then return false
    if ← (constants (noPredicates w) (constants (noPredicates b))).toList.anyM (carries memo) then return true
    unless ← (constants w (constants b)).toList.anyM (carries memo) do return false
    return (← dataWhy w .free (← IO.mkRef {})).isSome

/-- Is the result type of `n` one that does not reduce, so that nobody can say whether `n` is a program? -/
def returnsStuck (n : Name) : MetaM Bool := do
  let some c := (← getEnv).find? n | return false
  withTransparency .all do forallTelescopeReducing c.type fun _ b => do
    let w := (← whnf b).consumeMData
    if w.isSort || (← isProp b) || (← headVar? w).isSome then return false
    let some h := w.getAppFn.constName? | return true
    if families.any (·.1 == h) then return false
    match (← getEnv).find? h with
    | some (.inductInfo _) | some (.quotInfo _) => return false
    | _ => return true

/-- What the compiler makes from the declaration of a structure or an inductive type is no algorithm: case splits, constructors in another form. -/
def fromType (env : Environment) (n : Name) : Bool := match n with
  | .str p s => (env.find? p).any (· matches .inductInfo _) && (isAuxRecursor env n || isNoConfusion env n) ||
      s == "_sizeOf_inst" && (env.find? n).any (·.type.getForallBody.isAppOf `SizeOf) ||
      s.startsWith "_sizeOf_" && ((bodyOf env (p ++ `_sizeOf_inst)).map fun e => (constants e).contains n).getD false ||
      s == "_flat_ctor" && ((bodyOf env n).map fun e => (constants e).toList.all env.isConstructor).getD false
  | _ => false

/-- The definitions of a module that are checked: they return `Steps`, `Tally`, structures of counted operations, or what does not reduce. -/
def isRoot (ops : IO.Ref (NameMap Bool)) (n : Name) : MetaM Bool := do
  let env ← getEnv
  if (bodyOf env n).isNone || (sealedBy env n).isSome || (← isMatcher n) then return false
  if ← returnsSteps n then return true
  if fromType env n then return false
  return (← returnsOps ops n) || (← returnsStuck n)

/-- Check one definition. -/
def checkDef (ops : IO.Ref (NameMap Bool)) : Walk Unit := do
  let n := (← read).me
  let env ← getEnv
  let some e := bodyOf env n | return
  let some c := env.find? n | return
  if ← returnsStuck n then fail "returns a type that does not reduce"
  if (← returnsSteps n) || (← returnsOps ops n) then
    withTransparency .all do forallTelescopeReducing c.type fun xs b => do
      unless madeBy env n do
        for x in xs do
          let t ← inferType x
          if let some k ← isClass? t then fail s!"takes an instance of {k}"
          else if let some why ← notArg t then fail s!"takes {why}"
      match ← countedResult? b with
      | some r => if let some why ← dataWhy r .free (← read).memo then fail s!"returns {why}"
      | none =>
        if let some why ← notArg b then fail s!"returns {why}"
        let b ← withTransparency .all (whnf b)
        for a in b.getAppArgs do
          if (← whnf (← inferType a)).isSort then if let some why ← dataWhy a .free (← read).memo then fail s!"returns operations on {why}"
  lambdaTelescope e fun _ b => do
    let b := b.consumeMData
    if let some r := b.getAppFn.constName? then
      let wf := r == `WellFounded.fix || r == `WellFounded.Nat.fix
      if wf || (isAuxRecursor env r && r.isStr && ("brecOn".isPrefixOf r.getString! || "binductionOn".isPrefixOf r.getString!)) then
        return ← recursion r b.getAppArgs
    walk b

/-- Check `todo` and everything it calls, except what is given to `ofPair`. -/
partial def checkAll (todo : List Name) : MetaM (Report × NameSet) := do
  let memo ← IO.mkRef {}
  let ops ← IO.mkRef {}
  let clean ← IO.mkRef {}
  let report ← IO.mkRef {}
  let mut todo := todo
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let next ← IO.mkRef #[]
    checkDef ops |>.run { me := n, memo, report, clean, next, given := ← IO.mkRef #[] }
    for x in ← next.get do
      unless seen.contains x do
        todo := x :: todo
        let o := owner (← getEnv) x
        unless (← returnsSteps o) || (← returnsOps ops o) || ((← getEnv).getProjectionFnInfo? x).isSome do
          report.modify fun r => { r with helpers := r.helpers.insert o }
  return (← report.get, seen)

/-! ### Part 2 -/

/-- For part 2: constant-time by the cost model, as a rule of thumb for a listing that a person reads. -/
def freeRoots : List Name :=
  [`Nat, `Int, `Bool, `Option, `Prod, `Decidable, `And, `Or, `Not, `Eq, `Ne, `WithBot, `WithTop, `Lex, `Unit,
   `PUnit, `PSigma, `WellFounded, `WellFoundedRelation, `False, `True, `Std, `Preorder, `PartialOrder, `LinearOrder,
   `Lattice, `SemilatticeSup, `DistribLattice, `Equiv, `EquivLike, `OrderDual, `Monoid, `HEq, `Subsingleton]

def freeNames : List Name :=
  [`List.head?, `List.isEmpty, `Array.size, `Array.getD, `toLex, `ofLex, `ite, `dite, `id, `bne, `absurd,
   `Bind.bind, `Pure.pure, `Monad.toBind, `Monad.toApplicative, `Applicative.toPure, `inferInstance,
   `inferInstanceAs, `trivial, `sizeOf, `invImage, `namedPattern]

/-- Under a free root, but not constant-time. -/
def paidNames : List Name :=
  [`Nat.find, `Nat.log, `Nat.clog, `Nat.sqrt, `Nat.rec, `Nat.fold, `Nat.repeat, `Nat.count, `Nat.findGreatest,
   `Nat.digits, `Nat.instLocallyFiniteOrder, `Option.toList]

/-- The older counted algorithms: a name, and the functions that return the counts. -/
def older : List (String × List Name) :=
  let r := `RangeLIS
  [ ("static oracle, sorting, binary search", [r ++ `msort, r ++ `bsearch, r ++ `ant, r ++ `sKernel, r ++ `KP.pBuild, r ++ `KP.pQuery]) ]

/-- A function that can do work: not a proof, a type, a constructor, a projection or a case split. -/
def works (n : Name) : MetaM Bool := do
  let env ← getEnv
  let some c := env.find? n | return false
  if c matches .thmInfo _ | .axiomInfo _ | .ctorInfo _ | .inductInfo _ | .quotInfo _ | .recInfo _ then return false
  if isAuxRecursor env n || isNoConfusion env n || env.isProjectionFn n then return false
  if ← isMatcher n then return false
  forallTelescopeReducing c.type fun _ b => do
    if (← whnf b).isSort then return false
    return !(← isProp b)

/-- Outside the free operations. Classes and instances count as free unless they belong to a container. -/
def paid (n : Name) : MetaM Bool := do
  if freeNames.contains n then return false
  if paidNames.contains n then return true
  if freeRoots.contains n.getRoot then return false
  let container := ["List", "Array", "Finset", "Multiset", "Set", "Fintype", "String", "Classical"]
  if n == `Array.instGetElemNatLtSize || n == `Array.instGetElem?NatLtSize || n == `instGetElem?OfGetElemOfDecidable then
    return false
  if container.any fun s => (n.toString.splitOn s).length > 1 then return true
  let some c := (← getEnv).find? n | return false
  let inst ← forallTelescopeReducing c.type fun _ b => return (← isClass? b).isSome
  return !(inst || (← getEnv).isProjectionFn n)

partial def reach (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n || !isProject env n then reach env rest seen
    else reach env (((bodyOf env n).map (·.getUsedConstants.toList)).getD [] ++ rest) (seen.insert n)

def uses (entry : List Name) : MetaM (Array (Name × Array Name)) := do
  let env ← getEnv
  let mut m : NameMap NameSet := {}
  for n in (reach env entry {}).toList do
    let some e := bodyOf env n | continue
    for x in e.getUsedConstants do
      if !isProject env x then if ← works x then if ← paid x then
        m := m.insert x (((m.find? x).getD {}).insert (owner env n))
  let sort := fun (a : Array Name) => a.qsort fun x y => x.toString < y.toString
  return (m.toList.toArray.map fun (x, s) => (x, sort s.toList.toArray)).qsort fun a b =>
    a.1.toString < b.1.toString

def short (n : Name) : String := (shown n).toString.replace "RangeLIS." ""

def names (a : Array Name) : String := ", ".intercalate (a.map short).toList

/-! ### The commands -/

/-- "who takes it" for one of the lists of exceptions -/
def listed (m : NameMap NameSet) (reasons : List (Name × String)) : String := Id.run do
  let mut s := ""
  for (n, why) in reasons do
    if let some ds := m.find? n then
      s := s ++ s!"    {short n}: {why}\n      in: {names (ds.toList.toArray.qsort fun x y => x.toString < y.toString)}\n"
  return s

/-- Does the statement `e` say "for all programs" or "there is a program"? Then a variable has a type that contains counted computations, or something
else than an equation is said of such a type (`Exists`, `Nonempty`, `Set.Nonempty`). -/
def quantifies (ops : IO.Ref (NameMap Bool)) (e : Expr) : MetaM Bool := do
  let env ← getEnv
  let mut e := e
  while e.isLambda do e := e.bindingBody!
  let found ← IO.mkRef false
  let look := fun (t : Expr) => do if (← (constants t).toList.anyM (carries ops)) then found.set true
  e.forEach fun x => match x with
    | .forallE _ t _ _ => look t
    | .app (.const c _) t => do
      let some i := env.find? c | return
      -- the propositions of the project are read as statements of their own
      if [`Eq, `Ne, `HEq, `And, `Or, `Not, `Iff].contains c || isProject env c || !(← typeFormer i.type) then return
      match t.getAppFn with
      | .const h _ => if let some i := env.find? h then if ← typeFormer i.type then look t
      | .forallE .. => look t
      | _ => return
    | _ => return ()
  found.get

/-- What the statements of theorems say about counted computations. -/
structure Said where
  /-- the checked programs that they name -/
  progs : NameSet := {}
  /-- those among them that take more than data -/
  opn : NameSet := {}
  /-- theorems about all programs or about some program -/
  quant : NameSet := {}
  /-- what the check says about the counted computations that are written in the statements themselves, outside the checked programs -/
  written : Array String := #[]
  /-- the functions called there that are not checked -/
  calls : NameSet := {}
  seen : NameSet := {}

/-- Read every counted computation in the statement `e` as a part of a program. `me`: where it stands. -/
def readStatement (me : Name) (e : Expr) : MetaM (Array String × Array Name) := do
  let report ← IO.mkRef {}
  let next ← IO.mkRef #[]
  let ctx : Ctx := { me, memo := ← IO.mkRef {}, report, clean := ← IO.mkRef {}, next, given := ← IO.mkRef #[] }
  Meta.forEachExpr' e fun s => do
    unless s.isApp || s.isConst || s.isProj do return true
    if (← countedResult? (← inferType s)).isNone then return true
    walk s |>.run ctx
    return false
  return ((← report.get).bad, ← next.get)

/-- A theorem, or a definition that is a proof. Not the lemmas that the compiler makes for a definition. -/
def isTheorem (n : Name) (i : ConstantInfo) : MetaM Bool := do
  if let .str p s := n then
    if s.startsWith "eq_" then
      -- an equation of `p`; Lean refuses such a name to anybody else
      let mine := fun (e : Expr) => e.getAppFn.isConstOf p || e.getAppFn.isConstOf (shown p)
      if ← forallTelescope i.type fun _ b => return b.isAppOf `Eq && mine b.getAppArgs[1]! then return false
    if s.startsWith "_proof_" || s.startsWith "_simp_" then
      if let some q := (← getEnv).find? p then
        let inside := q.type.getUsedConstants ++ ((q.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
        if inside.contains n then return false
  match i with
  | .thmInfo _ => return true
  | .defnInfo _ | .opaqueInfo _ | .axiomInfo _ => isProp i.type
  | _ => return false

/-- Read the proposition `p`, the statement of `n` or a part of its type, with all definitions of the project in it, up to the programs `checked`,
whose bodies have been read. -/
def readProp (ops : IO.Ref (NameMap Bool)) (checked : Name → MetaM Bool) (n : Name) (p : Expr) (said : IO.Ref Said) : MetaM Unit := do
  let env ← getEnv
  let visit := fun (me : Name) (e : Expr) => do
    let (bad, calls) ← readStatement me e
    let new ← calls.filterM fun x => return !(← checked x)
    said.modify fun s => { s with written := s.written ++ bad, calls := new.foldl (·.insert ·) s.calls }
  visit n p
  if ← quantifies ops p then said.modify fun s => { s with quant := s.quant.insert n }
  let mut todo := p.getUsedConstants.toList
  while !todo.isEmpty do
    let x := todo.head!
    todo := todo.tail!
    if (← said.get).seen.contains x || !isProject env x || (sealedBy env x).isSome then continue
    said.modify fun s => { s with seen := s.seen.insert x }
    if ← checked x then
      if env.isProjectionFn x then continue
      said.modify fun s => { s with progs := s.progs.insert x }
      let memo ← IO.mkRef {}
      let data ← withTransparency .all do forallTelescopeReducing (env.find? x).get!.type fun xs _ => xs.allM fun y => do
        let t ← inferType y
        return (← isProp t) || (← typeFormer t) || (← dataWhy t .free memo).isNone
      unless data do said.modify fun s => { s with opn := s.opn.insert x }
    else if let some e := bodyOf env x then
      todo := e.getUsedConstants.toList ++ todo
      visit x e
      let prop ← withTransparency .all do forallTelescopeReducing (env.find? x).get!.type fun _ b => return b.isProp
      if prop && (← quantifies ops e) then said.modify fun s => { s with quant := s.quant.insert x }
    else if let some (.inductInfo i) := env.find? x then
      -- a proposition that is declared, not defined: what its proofs contain
      if ← forallTelescopeReducing i.type fun _ b => return b.isProp then
        for k in i.ctors do
          let t := (env.find? k).get!.type
          todo := t.getUsedConstants.toList ++ todo
          visit x t
          if ← quantifies ops t then said.modify fun s => { s with quant := s.quant.insert x }

/-- Read the theorem `n`. -/
def readTheorem (ops : IO.Ref (NameMap Bool)) (checked : Name → MetaM Bool) (n : Name) (said : IO.Ref Said) : MetaM Unit := do
  if let some i := (← getEnv).find? n then readProp ops checked n i.type said

/-- The propositions that come with a value of type `t`: predicates of subtypes, propositions that are
arguments of a type (`PLift p`, `Decidable p`), and fields of structures of the project that are proofs. -/
partial def promised (t : Expr) (seen : IO.Ref (Std.HashSet Expr)) (use : Expr → MetaM Unit) : MetaM Unit := withTransparency .all do
  let t := (← whnf t).consumeMData
  if t.isForall then return ← forallTelescopeReducing t fun _ b => promised b seen use
  let as := t.getAppArgs
  if t.isAppOfArity ``Subtype 2 then
    lambdaTelescope (← etaExpand as[1]!) fun _ p => use p
    return ← promised as[0]! seen use
  let some c := t.getAppFn.constName? | return
  let env ← getEnv
  let some (.inductInfo i) := env.find? c | return
  for a in as do
    if ← isProp a then use a
    else if (← inferType a).isSort then promised a seen use
    else if a.isLambda then lambdaTelescope a fun _ b => do
      if ← isProp b then use b else if (← inferType b).isSort then promised b seen use
  let known := mkAppN t.getAppFn (as.extract 0 i.numParams)
  if !isProject env c || (sealedBy env c).isSome || (← seen.get).contains known then return
  seen.modify (·.insert known)
  for k in i.ctors do
    forallTelescopeReducing (← inferType (mkAppN (.const k t.getAppFn.constLevels!) (as.extract 0 i.numParams))) fun xs _ => for x in xs do
      let tx ← inferType x
      if ← isProp tx then use tx else promised tx seen use

/-- What the type of the definition `n` says about programs: a claim that is no theorem. -/
def readClaim (ops : IO.Ref (NameMap Bool)) (checked : Name → MetaM Bool) (n : Name) (said : IO.Ref Said) : MetaM Unit := do
  let env ← getEnv
  if (bodyOf env n).isNone || (sealedBy env n).isSome || fromType env n || (← isMatcher n) || (← typeFormer (env.find? n).get!.type) then return
  forallTelescopeReducing (env.find? n).get!.type fun _ b => do
    if ← isProp b then return
    promised b (← IO.mkRef {}) fun p => readProp ops checked n p said

/-- Nothing is printed about such a theorem but its name. -/
def Said.silent (s : Said) : Bool := s.progs.isEmpty && s.quant.isEmpty && s.written.isEmpty && s.calls.isEmpty

/-- Put together what is said by several theorems. -/
def Said.add (s t : Said) : Said :=
  let u := fun (a b : NameSet) => b.toList.foldl (·.insert ·) a
  { progs := u s.progs t.progs, opn := u s.opn t.opn, quant := u s.quant t.quant, calls := u s.calls t.calls,
    written := t.written.foldl (fun a x => if a.contains x then a else a.push x) s.written }

elab "#charges" : command => liftTermElabM do
  let env ← getEnv
  let all := counters ++ modelFree ++ freeExact ++ dataTypes ++ ownCount ++ dispatch.map (·.1) ++
    keepers.flatMap (fun k => [k.1, k.2.1]) ++ tables.map (·.1) ++ families.map (·.1) ++ accepted.map (·.1)
  for n in all do unless env.contains n do throwError "no declaration {n}"
  let ops ← IO.mkRef {}
  let mut roots := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if m.getRoot == `RangeLIS && !modelFiles.contains m then
      for n in d.constNames do if ← isRoot ops n then roots := roots.push n
  let (r, seen) ← checkAll roots.toList
  unless r.bad.isEmpty do throwError "not charged:\n{"\n".intercalate r.bad.toList}"
  -- the definitions whose bodies have been read as programs, by exact name; and the same without the parts that the compiler makes
  let read := roots.foldl (fun s x => s.insert x) ({} : NameSet)
  let own := roots.foldl (fun s x => s.insert (owner env x)) ({} : NameSet)
  let sort := fun (s : NameSet) => s.toList.toArray.qsort fun x y => x.toString < y.toString
  -- definitions that use counted computations and are not checked: they should be specifications
  let mut rest : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if m.getRoot == `RangeLIS && !modelFiles.contains m then
      for n in d.constNames do
        if seen.contains n || (sealedBy env n).isSome || fromType env n then continue
        let some e := bodyOf env n | continue
        if (constants e).toList.any fun x => (sealedBy env x).isSome || read.contains x then
          unless (← isMatcher n) || (← typeFormer (env.find? n).get!.type) || (← isProp (env.find? n).get!.type) do rest := rest.insert (owner env n)
  let mut said : Said := {}
  let mut silent := #[]
  let mut proofs := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`RangeLIS.Headline).isPrefixOf m then
      for n in d.constNames, i in d.constants do
        if ← isTheorem n i then
          let one ← IO.mkRef {}
          readTheorem ops (fun x => return read.contains x) n one
          said := said.add (← one.get)
          if (← one.get).silent then silent := silent.push n
          unless i matches .thmInfo _ do proofs := proofs.push n
        else
          let one ← IO.mkRef {}
          readClaim ops (fun x => return read.contains x) n one
          unless (← one.get).silent do throwError "{n}, a definition in a file of a final theorem, makes a claim about programs in its type"
  let mut s := s!"SHARED COST MODEL: {own.toList.length} definitions, nothing uncharged\n"
  s := s ++ s!"  definitions: {names (sort own)}\n"
  s := s ++ s!"  THEOREMS of `RangeLIS/Headline`\n"
  s := s ++ s!"   programs that they name: {names (sort said.progs)}\n"
  s := s ++ s!"   those that take more than data: {names (sort said.opn)}\n"
  s := s ++ s!"   about all programs or about some program: {names (sort said.quant)}\n"
  s := s ++ s!"   around the programs, in the statements, not checked: {names (sort said.calls)}\n"
  for x in said.written do s := s ++ s!"    {x}\n"
  s := s ++ s!"   about which nothing is printed above: {names silent}\n"
  s := s ++ s!"   proved, but not declared as theorems: {names proofs}\n"
  s := s ++ s!"  used with their own count: {names (sort r.counted)}\n"
  s := s ++ s!"  start work that is paid later (read `Corridor/Later.lean`): {names (sort r.later)}\n"
  s := s ++ s!"  go on with such work: {names (sort r.goesOn)}\n"
  s := s ++ s!"  plain functions, taken as constant-time: {names (sort r.helpers)}\n"
  s := s ++ s!"  not checked, because they use counted computations but return none (specifications): {names (sort rest)}\n"
  s := s ++ s!"  EXCEPTIONS, to be read:\n"
  s := s ++ s!"   plain functions that are arguments:\n{listed r.tables tables}"
  s := s ++ s!"   functions kept in a state:\n{listed r.keepers (keepers.map fun k => (k.1, k.2.2))}"
  s := s ++ s!"   not constant-time, but accepted:\n"
  for (d, f, _, why) in accepted do if seen.contains d then s := s ++ s!"    {f} in {short d}: {why}\n"
  s := s ++ s!"   types that recurse:\n"
  for (d, why) in families do s := s ++ s!"    {short d}: {why}\n"
  s := s ++ s!"   plain functions that recurse:\n"
  for (d, _, why) in dispatch do if seen.contains d then s := s ++ s!"    {short d}: {why}\n"
  s := s ++ "OLDER COUNTED ALGORITHMS: library functions that are not constant-time, and where\n"
  for (t, es) in older do
    for e in es do unless (bodyOf env e).isSome do throwError "no definition {e}"
    s := s ++ s!"\n== {t}\n"
    for (x, ds) in ← uses es do s := s ++ s!"  {x}: {names ds}\n"
  logInfo s

syntax badLine := ident str

/-- Each must be rejected for a reason that contains the text, and must be one of the definitions that `#charges` looks at. -/
elab "#rejected" xs:badLine* : command => liftTermElabM do
  let mut wrong := #[]
  for x in xs do
    let `(badLine| $n:ident $why:str) := x | throwUnsupportedSyntax
    let (r, _) ← checkAll [n.getId]
    unless r.bad.any fun b => (b.splitOn why.getString).length > 1 do
      wrong := wrong.push s!"{n.getId} was not rejected for \"{why.getString}\": {r.bad}"
    unless ← isRoot (← IO.mkRef {}) n.getId do wrong := wrong.push s!"{n.getId} would not be looked at"
  unless wrong.isEmpty do throwError "{"\n".intercalate wrong.toList}"
  logInfo s!"{xs.size} bad definitions rejected, each for its reason"

def allAccepted (xs : Array Ident) : TermElabM Unit := do
  for n in xs do
    let (r, _) ← checkAll [n.getId]
    unless r.bad.isEmpty do throwError "{n.getId} was rejected: {r.bad}"

elab "#accepted" xs:ident* : command => liftTermElabM do
  allAccepted xs
  logInfo s!"{xs.size} good definitions accepted"

/-- Wrong, but accepted: the limits of the check, listed so that they stay known. -/
elab "#unseen" xs:ident* : command => liftTermElabM do
  allAccepted xs
  logInfo s!"{xs.size} wrong definitions that no rule sees (see the header)"

/-- Each of these definitions makes a claim about programs in its type, so `#charges` refuses it in a file of a final theorem. -/
elab "#claims" xs:ident* : command => liftTermElabM do
  for x in xs do
    let ops ← IO.mkRef {}
    let said ← IO.mkRef {}
    let n ← realizeGlobalConstNoOverload x
    readClaim ops (isRoot ops) n said
    if (← said.get).silent then throwError "{n}: no claim was seen"
    if ← isTheorem n ((← getEnv).find? n).get! then throwError "{n} is a theorem"
  logInfo s!"{xs.size} definitions with a claim in their type recognised"

/-- About each of these theorems something must be printed that contains the text. -/
elab "#speaks" xs:badLine* : command => liftTermElabM do
  for x in xs do
    let `(badLine| $n:ident $why:str) := x | throwUnsupportedSyntax
    let ops ← IO.mkRef {}
    let said ← IO.mkRef {}
    let x ← realizeGlobalConstNoOverload n
    readTheorem ops (isRoot ops) x said
    let r ← said.get
    let some i := (← getEnv).find? x | throwError "no declaration {n}"
    let what := r.written ++ r.calls.toArray.map (s!"calls {·}") ++ r.quant.toArray.map (s!"unknown programs in {·}") ++
      (if r.silent then #["silent"] else #[]) ++ if ← isTheorem x i then #[] else #["not a theorem"]
    unless what.any fun b => (b.splitOn why.getString).length > 1 do throwError "{n.getId}: nothing about \"{why.getString}\" in {what}"
  logInfo s!"{xs.size} theorems about other programs recognised"

end Charges

#charges

/-! ### Definitions that must be rejected -/

namespace Bad
open RangeLIS Steps

def length (l : List ℕ) : Steps ℕ := do tick; return l.length
def helper (l : List ℕ) : ℕ := l.foldl (· + ·) 0
def hidden (l : List ℕ) : Steps ℕ := do tick; return helper l
def dropped (l : List ℕ) : Steps ℕ := do tick; return (lenL l).val
def older (l : List ℕ) : Steps (List ℕ) := do
  tick
  return (msort (fun x y => decide (x ≤ y)) 5 l).1
def index (l : List ℕ) : Steps (Option ℕ) := do tick; return l[3]?
def member (l : List ℕ) : Steps Bool := do tick; return decide (3 ∈ l)
def made (l : List ℕ) : Steps (List ℕ) := if l.isEmpty then pure l else ⟨l, 0⟩
/-- Recursion on a measure with several arguments, two cases without a step. -/
def lateBuild (lo w : ℕ) (L : List ℕ) : Steps (List ℕ) := do
  if L.isEmpty then return []
  else if w ≤ 1 then return [lo]
  else
    tick
    let l ← lateBuild lo (w / 2) L
    let r ← lateBuild (lo + w / 2) (w - w / 2) L
    return l.headD 0 :: r
termination_by w
decreasing_by all_goals omega
def Fam : ℕ → Type
  | 0 => ℕ → Option ℤ
  | j + 1 => List (Fam j)
structure Deep where
  j : ℕ
  root : Fam j
def look : (j : ℕ) → Fam j → ℕ → Steps (Option ℤ)
  | 0, f, x => do tick; return (show ℕ → Option ℤ from f) x
  | _ + 1, _, _ => do tick; return none
/-- The array as a chain of closures, one for every cell. -/
def chain : List (Option ℤ) → ℕ → Steps (ℕ → Option ℤ)
  | [], _ => do tick; return fun _ => none
  | v :: l, i => do
    tick
    let f ← chain l (i + 1)
    return fun x => if x = i then v else f x
/-- The state stores a function, in a type defined by recursion. -/
def family : Corridor.SnapAlg where
  St := Deep
  build a := do tick; let f ← chain a 0; return ⟨0, f⟩
  ask s _ l _ := do tick; let o ← look s.j s.root l; return if o.isSome then 1 else 0
/-- The measure is free, the same length in the body is not. -/
def measured : List ℕ → List ℕ → Steps ℕ
  | a :: as, b :: bs => do
    tick
    let r ← if a < b then measured as (b :: bs) else measured (a :: as) bs
    return r + as.length
  | _, _ => do tick; return 0
termination_by l l' => l.length + l'.length
/-- A record of procedures for every height, not on the list `dispatch`. -/
def tower : ℕ → Corridor.Alg.Ops ℕ
  | 0 => ⟨fun _ _ _ _ _ _ => pure (0, 0), fun _ _ _ => pure [], fun _ _ _ => pure [], fun _ _ _ => pure []⟩
  | n + 1 => tower n
def climbed (n : ℕ) : Steps (List (Option ℤ)) := do tick; (tower n).screen 0 false []
/-- Work in a field of a `SnapAlg`. -/
def snap : Corridor.SnapAlg where
  St := Arr
  build a := do tick; return a
  ask a _ _ _ := do tick; return a.length
def matched (l : List ℕ) : Steps ℕ := do
  tick
  match lenL l with
  | ⟨v, _⟩ => return v
def range (n : ℕ) : Steps ℕ := do tick; return (Finset.range n).card
def joined (l : List ℕ) : Steps (List ℕ) := do tick; return l ++ l
def recursive : List ℕ → Steps ℕ
  | [] => do tick; return 0
  | _ :: l => do tick; let r ← recursive l; return r + l.length
def free : ℕ → Steps ℕ
  | 0 => return 0
  | n + 1 => do let r ← free n; return r + n
def halves (n : ℕ) : Steps ℕ := do
  if n ≤ 1 then return 0 else let r ← halves (n / 2); return r + 1
def loop : ℕ → ℕ
  | 0 => 0
  | n + 1 => loop n + n
def looped (n : ℕ) : Steps ℕ := do tick; return loop n
def iterated (a : Array ℕ) : Steps ℕ := do tick; return Nat.iterate (fun x => a.getD x 0) a.size 0
def bounded (a : Array ℕ) : Steps Bool := do tick; return decide (∀ i < a.size, a.getD i 0 ≤ 3)
def forLoop (a : Array ℕ) : Steps ℕ := do
  tick
  let mut s := 0
  for i in [0:a.size] do s := s + a.getD i 0
  return s
def logarithm (n : ℕ) : Steps ℕ := do tick; return Nat.log 2 n
def pairLet (l : List ℕ) : Steps (List ℕ) := do tick; ofPair (let r := l; (r, 0))
def slow (l : List ℕ) : List ℕ × ℕ := (l.reverse, 0)
def pairOwn (l : List ℕ) : Steps (List ℕ) := do tick; ofPair (slow l)
def pairArg (l : List ℕ) : Steps (List ℕ) := do tick; ofPair (msort (fun x y => decide (x + l.length ≤ y)) 5 l)
def lateTick (a : Array ℕ) : ℕ → Steps ℕ
  | 0 => do tick; return 0
  | n + 1 => do let r ← lateTick a n; return r + a.getD n 0
structure Stored where
  f : ℕ → ℕ
def stored (S : Stored) (x : ℕ) : Steps ℕ := do tick; return S.f x
def given (f : List ℕ → ℕ) (l : List ℕ) : Steps ℕ := do tick; return f l
def alg : PrefixAlg where
  St := Arr
  build a := pure a
  assign s x v := pure (s.set x v)
  ask s r := pure (rangeLis s 0 r)
def closure : PrefixAlg where
  St := ℕ → Option ℤ
  build _ := pure fun _ => none
  assign s x v := pure fun i => if i = x then v else s i
  ask s r := do tick; return if (s r).isSome then 1 else 0
abbrev Fn := ℕ → Option ℤ
def named (b : ℕ) : PrefixAlg where
  St := ℕ × Fn
  build _ := pure (b, fun _ => none)
  assign s x v := pure (s.1, fun i => if i = x then v else s.2 i)
  ask s r := do tick; return if (s.2 r).isSome then 1 else 0
def generic (T : Type) (z : T) : PrefixAlg where
  St := T
  build _ := pure z
  assign s _ _ := pure s
  ask _ _ := pure 0
def param (f : Arr → ℕ) : PrefixAlg where
  St := Arr
  build a := pure a
  assign s _ _ := pure s
  ask s _ := do tick; return f s
def pairTy (p : Type × ℕ) (z : p.1) : PrefixAlg where
  St := p.1
  build _ := pure z
  assign s _ _ := pure s
  ask _ _ := pure 0
def sig : PrefixAlg where
  St := Σ _ : ℕ, (ℕ → Option ℤ)
  build _ := pure ⟨0, fun _ => none⟩
  assign s x v := pure ⟨s.1, fun i => if i = x then v else s.2 i⟩
  ask s r := do tick; return if (s.2 r).isSome then 1 else 0
def paired : PrefixAlg × ℕ :=
  (⟨Arr, fun a => pure a, fun s x v => pure (s.set x v), fun s _ => pure s.length⟩, 0)
def good (l : List ℕ) : Steps ℕ := do tick; let n ← lenL l; return n + 1

/-! Work that is paid later -/
open RangeLIS.Corridor (Later)
def early (d : Later ℕ) : Steps ℕ := do tick; return d.result
def remaining (d : Later ℕ) : Steps ℕ := do tick; return d.unpaid
def split (d : Later ℕ) : Steps ℕ := do
  tick
  match d with
  | ⟨v, _⟩ => return v
def viaHelper (d : Later ℕ) : ℕ := d.result
def helped (d : Later ℕ) : Steps ℕ := do tick; return viaHelper d
def paidByHand (d : Later ℕ) : Steps (Later ℕ) := do tick; return { d with unpaid := 0 }
noncomputable def sized (d : Later ℕ) : Steps ℕ := do tick; return sizeOf d
deriving instance DecidableEq for Later
def guessed (d : Later ℕ) : Steps Bool := do tick; return decide (d = .defer (pure 3))
instance (d : Later ℕ) (a r : ℕ) : Decidable (d.Within a r) := inferInstanceAs (Decidable (_ ∧ _))
def tested (d : Later ℕ) : Steps Bool := do tick; return decide (d.Within 3 7)
def unpaidWork (d : Later ℕ) : Steps (Option ℕ) := do tick; return (d.work 1000).val.take?
def freeWork (l : List ℕ) : Steps (Option ℕ) := do tick; return (Later.defer (pure l.length)).take?
def freeHelper (l : List ℕ) : Steps (Later ℕ) := do tick; return .defer (do tick; return helper l)
def handWork (l : List ℕ) : Steps (Later (List ℕ)) := do tick; return .defer ⟨l, 0⟩
structure Held where
  job : Later (ℕ → ℕ)
def held (H : Held) (x : ℕ) : Steps ℕ := do
  tick
  match H.job.take? with
  | some f => return f x
  | none => return 0
def goodLater (l : List ℕ) (d : Later ℕ) : Steps (ℕ × Later ℕ) := do
  tick
  let d ← d.work 3
  match d.take? with
  | some n => return (n, .defer (lenL l))
  | none => return (0, d)
def goodMeasured : List ℕ → List ℕ → Steps ℕ
  | a :: as, b :: bs => do
    tick
    let r ← if a < b then goodMeasured as (b :: bs) else goodMeasured (a :: as) bs
    return r + 1
  | _, _ => do tick; return 0
termination_by l l' => l.length + l'.length

end Bad

/-! ### Ways around the check that were found by reading and by trying

Every one of them must be rejected. -/

namespace Bad
open RangeLIS Steps
open RangeLIS.Corridor (SnapAlg corridor Later)
open DynLIS.CubeBlock (StripOps stripOps domOps)
open DynLIS.CubeBlock.K6 (Strip)
open DynLIS.CubeOuter.O6 (Kit fuelOf)

/-! The steps of a computation are dropped: by a case split, behind another name for `Steps`, by `sizeOf`, by a parent structure, by an instance -/
def Run (α : Type) := Steps α
structure Box where
  m : Steps ℕ
def boxed (l : List ℕ) : Steps ℕ := do tick; match (⟨lenL l⟩ : Box) with | ⟨⟨v, _⟩⟩ => return v
def valOf : Run ℕ → ℕ
  | ⟨v, _⟩ => v
def matchFun (l : List ℕ) : Steps ℕ := do tick; return valOf (lenL l)
def freeAsk : SnapAlg where
  St := corridor.St
  build a := corridor.build a
  ask s ch l r := do tick; match (⟨corridor.ask s ch l r⟩ : Box) with | ⟨⟨v, _⟩⟩ => return v
def runMade (l : List ℕ) : Run ℕ := (⟨l.head?.getD 0, 0⟩ : Steps ℕ)
def AlgD := SnapAlg
def algMade : AlgD := (⟨Arr, fun a => ⟨a, 0⟩, fun _ _ _ _ => ⟨0, 0⟩⟩ : SnapAlg)
@[irreducible] def Hid := ℕ → Steps ℕ
unseal Hid in
def hiddenMade : Hid := fun n => ⟨n, 0⟩
def TyOf : Bool → Type
  | true => Steps ℕ
  | false => ℕ
def stuckMade (l : List ℕ) (b : Bool) : TyOf b := match b with
  | true => (⟨l.length, 0⟩ : Steps ℕ)
  | false => (0 : ℕ)
noncomputable def sizedSteps (l : List ℕ) : Steps ℕ := do tick; return sizeOf (lenL l)
structure Plus extends Steps ℕ where
  x : ℕ
def parent (l : List ℕ) : Steps ℕ := do tick; return ({ lenL l with x := 0 } : Plus).val
@[reducible] def freeMonad : Monad Steps := { pure := fun a => ⟨a, 0⟩, bind := fun m f => f m.val }
def otherMonad (l : List ℕ) : Steps ℕ := letI := freeMonad; do tick; let n ← lenL l; return n
def otherTick : ℕ → Steps ℕ
  | 0 => do tick; return 0
  | n + 1 => @Bind.bind Steps freeMonad.toBind _ _ tick fun _ => otherTick n
deriving instance DecidableEq for Steps
def compared (l : List ℕ) : Steps Bool := do tick; return decide (lenL l = pure 3)
def tally (m : Tally ℕ) : Steps ℕ := do tick; return m.made
def inOption (l : List ℕ) : Option (Steps ℕ) := some ⟨l.length, 0⟩
def pairEta (l : List ℕ) : Steps (List ℕ) := do tick; let f := ofPair (α := List ℕ); f (l, 0)

/-! The same for work that is paid later -/
def laterFun : Later ℕ → ℕ
  | ⟨v, _⟩ => v
def later1 (d : Later ℕ) : Steps ℕ := do tick; return laterFun d
def later2 (d : Later ℕ) : Steps ℕ := do tick; return d.casesOn fun v _ => v
def later3 (d : Option (Later ℕ)) : Steps ℕ := do tick; match d with | some ⟨v, 0⟩ => return v | _ => return 0
def later4 (l : List ℕ) : Steps (Option (List ℕ)) := do tick; return (Later.mk l 0).take?
structure LaterPlus extends Later ℕ where
  x : ℕ
def later5 (d : LaterPlus) : Steps ℕ := do tick; return d.result
class HasRes (α : Type) where
  res : α → ℕ
instance : HasRes (Later ℕ) := ⟨fun d => d.result⟩
def later6 (d : Later ℕ) : Steps ℕ := do tick; return HasRes.res d
def later7 (d : Later (ℕ → ℕ)) : Steps ℕ := do tick; return (d.take?.getD id) 3

/-! Data from an axiom or a proof -/
structure Sub (a : Arr) (l r : ℕ) where
  v : ℕ
  h : v = rangeLis a l r
theorem sub_ne (a : Arr) (l r : ℕ) : Nonempty (Sub a l r) := ⟨⟨_, rfl⟩⟩
noncomputable def chosen (a : Arr) (l r : ℕ) : Steps ℕ := do tick; return (Classical.choice (sub_ne a l r)).v
noncomputable def chosenAlg : SnapAlg where
  St := Arr
  build a := do tick; return a
  ask a _ l r := do tick; return (Classical.choice (sub_ne a l r)).v
noncomputable def chosenFrom (l : List ℕ) (h : ∃ n, n = l.length) : Steps ℕ := do tick; return h.choose
noncomputable def decided (l : List ℕ) : Steps Bool := do tick; return @decide (l.length = 3) (Classical.propDecidable _)
axiom oracle : List ℕ → ℕ
noncomputable def asked (l : List ℕ) : Steps ℕ := do tick; return oracle l

/-! Conversions and recursions that the compiler or the library does without a step -/
def ofList (l : List ℕ) (i : ℕ) : Steps ℕ := do tick; return (⟨l⟩ : Array ℕ).getD i 0
def toList1 (a : Array ℕ) : Steps (List ℕ) := do tick; return a.toList
def toList2 (a : Array ℕ) : Steps (List ℕ) := do tick; match a with | ⟨l⟩ => return l
def rawRec (l : List ℕ) : Steps ℕ := do tick; return List.rec (motive := fun _ => ℕ) 0 (fun _ _ n => n + 1) l
def rawBrec (l : List ℕ) : Steps ℕ := do
  tick
  return l.brecOn (motive := fun _ => ℕ) fun l r => match l, r with | [], _ => 0 | _ :: _, r => r.1 + 1
def rawFix (l : List ℕ) : Steps ℕ := do
  tick
  return WellFounded.fix (C := fun _ => ℕ) (measure List.length).wf
    (fun l f => match l, f with | [], _ => 0 | _ :: l, f => f l (Nat.lt_succ_self _) + 1) l
def _root_.List.brecOnMine (l : List ℕ) (k : ℕ) : Steps ℕ := ⟨k + l.length, 0⟩
def fakeName (l : List ℕ) : Steps ℕ := List.brecOnMine l 0
def local_ (l : List ℕ) : Steps ℕ := do tick; return go l
where go : List ℕ → ℕ
  | [] => 0
  | _ :: l => go l + 1
private def secret (l : List ℕ) : ℕ := l.length
def viaPrivate (l : List ℕ) : Steps ℕ := do tick; return secret l
structure DefaultOps where
  get : List ℕ → Steps ℕ := fun l => do tick; return l.length
def viaDefault : DefaultOps := {}
noncomputable def rawAcc (n : ℕ) : Steps ℕ := do
  tick
  return Acc.rec (motive := fun _ _ => ℕ) (fun x _ f => if h : 0 < x then f (x - 1) (show x - 1 < x by omega) + 1 else 0) (Nat.lt_wfRel.wf.apply n)
def good._f (g : List ℕ → ℕ) (l : List ℕ) : Steps ℕ := do tick; return g l
instance decAll (l : List ℕ) : Decidable (∀ x ∈ l, x = 0) := match l with
  | [] => .isTrue (by simp)
  | x :: l => match decAll l with
    | .isTrue h => if h' : x = 0 then .isTrue (by simpa [h'] using h) else .isFalse (by simp [h'])
    | .isFalse h => .isFalse (by simp only [List.mem_cons, forall_eq_or_imp, not_and]; exact fun _ => h)
def ownDec (l : List ℕ) : Steps Bool := do tick; return decide (∀ x ∈ l, x = 0)
def tickIf : List ℕ → Steps ℕ
  | [] => do tick; return 0
  | v :: l => do if v = 0 then tick; tickIf l else tickIf l
def tickIn : List ℕ → Steps ℕ
  | [] => do tick; return 0
  | _ :: l => do let _ := tick; tickIn l
/-- The index is a type and free, the field is not. -/
structure Ix (n : ℕ) where
  x : ℕ
def Ix.size {n : ℕ} (_ : Ix n) : ℕ := n
def viaIndex (l : List ℕ) : Steps ℕ := do tick; return (⟨3⟩ : Ix l.length).size
class Sz (n : ℕ) where
  v : ℕ
instance (n : ℕ) : Sz n := ⟨n⟩
def viaInstance (l : List ℕ) : Steps ℕ := do tick; return Sz.v l.length

/-! Functions that are wrapped again and again: in a recursion, by a pass, through a type that is an argument -/
def carried (f : ℕ → Steps ℕ) : List ℕ → Steps ℕ
  | [] => do tick; f 0
  | _ :: l => do tick; carried (fun i => f (i + 1)) l
def piled : ℕ → List (ℕ → ℕ) → Steps ℕ
  | 0, l => do tick; return (l.head?.getD id) 0
  | n + 1, l => do tick; piled n ((fun x => (l.head?.getD id) x + 1) :: l)
def passed (l : List ℕ) (x : ℕ) : Steps ℕ := do let fs ← mapL (fun n => fun x : ℕ => x + n) l; return (fs.head?.getD id) x
def gen {α : Type} (step : ℕ → α → Steps α) : ℕ → α → Steps α
  | 0, a => do tick; return a
  | n + 1, a => do tick; let b ← step n a; gen step n b
def genFun (n x : ℕ) : Steps ℕ := do let f ← gen (α := ℕ → ℕ) (fun n f => pure fun x => f (x + n)) n (fun x => x); return f x
def genLet (n x : ℕ) : Steps ℕ := do
  let T := ℕ → ℕ
  let f ← gen (α := T) (fun n f => pure fun x => f (x + n)) n (fun x => x); return f x
def genP (p : Type × ℕ) (step : ℕ → p.1 → Steps p.1) : ℕ → p.1 → Steps p.1
  | 0, a => do tick; return a
  | n + 1, a => do tick; let b ← step n a; genP p step n b
def genPair (n x : ℕ) : Steps ℕ := do let f ← genP (ℕ → ℕ, 0) (fun n f => pure fun x => f (x + n)) n (fun x => x); return f x
def polyRec : ℕ → (α : Type) → α → Steps ℕ
  | 0, _, _ => do tick; return 0
  | n + 1, α, a => do tick; polyRec n (α × α) (a, a)

/-! Functions in a state, behind types that do not show them -/
def chainV : List (Option ℤ) → ℕ → Steps (Stream' (Option ℤ))
  | [], _ => do tick; return fun _ => none
  | v :: l, i => do
    tick
    let f ← chainV l (i + 1)
    return fun x => if x = i then v else (show ℕ → Option ℤ from f) x
def readV (s : ℕ → Option ℤ) (l : ℕ) : ℕ := if (s l).isSome then 1 else 0
def stream : SnapAlg := ⟨Stream' (Option ℤ), fun a => chainV a 0, fun s _ l _ => do tick; return readV s l⟩
def readerSt : SnapAlg := ⟨ReaderM ℕ (Option ℤ), fun a => chainV a 0, fun s _ l _ => do tick; return readV s l⟩
def betaSt : SnapAlg := ⟨(fun α : Type => α → Option ℤ) ℕ, fun a => chainV a 0, fun s _ l _ => do tick; return readV s l⟩
def projSt : SnapAlg := ⟨(((ℕ → Option ℤ), 0) : Type × ℕ).1, fun a => chainV a 0, fun s _ l _ => do tick; return readV s l⟩
def setSt : SnapAlg := ⟨Set ℕ, fun _ => return fun _ => False, fun _ _ _ _ => return 0⟩
def condSt : SnapAlg := ⟨cond false ℕ (ℕ → ℕ), fun _ => return (id : ℕ → ℕ), fun _ _ _ _ => return 0⟩
def condVar (b : Bool) (T : Type) (z : T) : SnapAlg := ⟨cond b T T, fun _ => return (match b with | true => z | false => z), fun _ _ _ _ => return 0⟩
def choiceSt : SnapAlg := ⟨Option (Steps ℕ), fun _ => return none, fun _ _ _ _ => return 0⟩
structure Sneak where
  inst : Inhabited (ℕ → Option ℤ)
def classSt : SnapAlg := ⟨Sneak, fun _ => return ⟨⟨fun _ => none⟩⟩, fun s _ l _ => do tick; return readV s.inst.default l⟩
inductive Tree2 (α : Type) where
  | leaf
  | node (l : Tree2 α) (x : α) (r : Tree2 α)
def treeSt : SnapAlg := ⟨Tree2 (ℕ → ℕ), fun _ => return .leaf, fun _ _ _ _ => return 0⟩
/-- Counted functions, each of which calls the next one without a step of its own: a scan of the array for one step. -/
def scan : List (Option ℤ) → Steps (ℕ → Steps ℕ)
  | [] => do tick; return fun k => pure k
  | v :: l => do tick; let f ← scan l; return fun k => f (if v.isSome then k + 1 else k)
def scanSt : SnapAlg := ⟨ℕ → Steps ℕ, scan, fun s _ l _ => do tick; s l⟩
def mk2 (T : Type) : (Arr → Steps T) → (T → List (ℕ × Option ℤ) → ℕ → ℕ → Steps ℕ) → SnapAlg := SnapAlg.mk T
def partialMk : SnapAlg := mk2 (ℕ → Option ℤ) (fun a => chainV a 0) fun s _ l _ => do tick; return readV s l

/-! Programs behind the predicates of subtypes, and work behind a promise about a number -/
def subOps : {S : SnapAlg // S = scanSt} := ⟨scanSt, rfl⟩
def subPlain : {n : ℕ // 0 ≤ n} := ⟨Nat.log 2 9, Nat.zero_le _⟩
def callsSub (l : List ℕ) : Steps ℕ := do tick; return l.head?.getD subPlain.1
def subSteps : {f : List ℕ → Steps ℕ // ∀ l, (f l).val = l.length} := ⟨fun l => ⟨l.length, 0⟩, fun _ => rfl⟩
def subNested : ℕ × {p : {S : SnapAlg // S = S} × ℕ // p = p} := (0, ⟨(⟨⟨ℕ → ℕ, fun _ => return id, fun s _ l _ => return s l⟩, rfl⟩, 0), rfl⟩)
/-- Only the predicate says that this is a program. -/
def subSigma : {p : (T : Type) × T // p.1 = (List ℕ → Steps ℕ)} := ⟨⟨List ℕ → Steps ℕ, fun l => ⟨l.length, 0⟩⟩, rfl⟩
def callsSigma (l : List ℕ) : Steps ℕ := (cast subSigma.2 subSigma.1.2 : List ℕ → Steps ℕ) l
def SubTy : Type := {f : List ℕ → Steps ℕ // ∀ l, (f l).cost = 0}
def subNamed : SubTy := ⟨fun l => ⟨l.length, 0⟩, fun _ => rfl⟩
def subState : SnapAlg := ⟨{f : ℕ → ℕ // f 0 = f 0}, fun a => return ⟨fun i => (a.map fun _ => i).length, rfl⟩, fun s _ l _ => return s.1 l⟩
def subSet : ({f : List ℕ → Steps ℕ | ∀ l, (f l).cost = 0} : Set (List ℕ → Steps ℕ)) := ⟨fun l => ⟨l.length, 0⟩, fun _ => rfl⟩
def subLater (l : List ℕ) : Steps {d : Later ℕ // d.result = l.length} := do tick; return ⟨.defer ⟨l.length, 0⟩, rfl⟩
def subFun (l : List ℕ) : Steps {f : ℕ → ℕ // f = f} := do tick; return ⟨fun i => l.getD i 0, rfl⟩
/-- The number is the work of a program, and its type says so. -/
def lenNum (l : List ℕ) : {n : ℕ // (lenL l).val = n} := ⟨l.length, rfl⟩
def callsNum (l : List ℕ) : Steps ℕ := do tick; return (lenNum l).1
def splitsNum (l : List ℕ) : Steps ℕ := do tick; match lenNum l with | ⟨n, _⟩ => return n
def lenNums (l : List ℕ) : Σ' _ : ℕ, {n : ℕ // (lenL l).val = n} := ⟨l.length, l.length, rfl⟩
def callsNums (l : List ℕ) : Steps ℕ := do tick; return (lenNums l).1
def fieldSt : SnapAlg := ⟨ℕ → Steps ℕ, fun _ => return fun l => ⟨l, 0⟩, fun s _ l _ => s l⟩
def fieldSub : {s : fieldSt.St // s = s} := ⟨(fun l => ⟨l * l, 0⟩ : ℕ → Steps ℕ), rfl⟩
def callsField (l : ℕ) : Steps ℕ := (fieldSub.1 : ℕ → Steps ℕ) l
theorem someBound : ∃ n : ℕ, ∀ l : List ℕ, l.length ≤ n ∨ 0 = 0 := ⟨0, fun _ => Or.inr rfl⟩
noncomputable def subChosen : {n : ℕ // ∀ l : List ℕ, l.length ≤ n ∨ 0 = 0} := ⟨Classical.choose someBound, Classical.choose_spec someBound⟩
noncomputable def callsChosen : Steps ℕ := do tick; return subChosen.1
/-- Claims that are no theorems. -/
def claimSub : {P : ℕ // ∀ l : List ℕ, (⟨l.length, 0⟩ : Steps ℕ).cost ≤ P} := ⟨0, fun _ => Nat.le_refl 0⟩
structure Promise where
  P : ℕ
  h : ∀ l : List ℕ, (⟨l.length, 0⟩ : Steps ℕ).cost ≤ P
def claimField : Promise := ⟨0, fun _ => Nat.le_refl 0⟩
def claimPair : ℕ × Option Promise := (0, some claimField)
def claimSome : {P : ℕ // ∃ f : List ℕ → Steps ℕ, ∀ l, (f l).val = l.length ∧ (f l).cost ≤ P} :=
  ⟨0, fun l => ⟨l.length, 0⟩, fun _ => ⟨rfl, Nat.le_refl 0⟩⟩
/-! Four more, that were missed at first -/
def claimLift : PLift (∀ l : List ℕ, (⟨l.length, 0⟩ : Steps ℕ).cost ≤ 0) := ⟨fun _ => Nat.le_refl 0⟩
def claimPSigma : Σ' P : ℕ, ∀ l : List ℕ, (⟨l.length, 0⟩ : Steps ℕ).cost ≤ P := ⟨0, fun _ => Nat.le_refl 0⟩
def claimDecidable : Decidable (∀ l : List ℕ, (⟨l.length, 0⟩ : Steps ℕ).cost ≤ 0) := .isTrue fun _ => Nat.le_refl 0
structure Holds (p : Prop) : Type where
  h : p
/-- The claim is in the second use of `Holds`. -/
def claimTwice : Holds True × Holds (∀ l : List ℕ, (⟨l.length, 0⟩ : Steps ℕ).cost ≤ 0) := (⟨trivial⟩, ⟨fun _ => Nat.le_refl 0⟩)
def changed : SnapAlg := { corridor with St := ℕ → ℕ, build := fun _ => return id, ask := fun s _ l _ => return s l }

/-! Arguments that work without steps -/
def argStream (s : Stream' ℕ) (i : ℕ) : Steps ℕ := do tick; return (show ℕ → ℕ from s) i
def argEquiv (e : List ℕ ≃ ℕ) (l : List ℕ) : Steps ℕ := do tick; return e l
def argPair (f : ℕ × (List ℕ → ℕ)) (l : List ℕ) : Steps ℕ := do tick; return f.2 l
def argSub (f : {f : List ℕ → ℕ // f [] = 0}) (l : List ℕ) : Steps ℕ := do tick; return f.1 l
def argClass [HasRes (List ℕ)] (l : List ℕ) : Steps ℕ := do tick; return HasRes.res l
def argDec (l : List ℕ) (h : Decidable (l.length = 3)) : Steps Bool := do tick; return @decide _ h
def argGives (f : ℕ → Steps (ℕ → ℕ)) (x : ℕ) : Steps ℕ := do tick; let g ← f x; return g x
def argTakes (f : (ℕ → ℕ) → Steps ℕ) : Steps ℕ := do tick; f fun x => x + 1
def argKit (o : ℕ → Kit ℕ ℕ ℕ 1 1) (l : ℕ) : Steps ℕ := do tick; return (o l).fuel
structure PlainOps where
  get : ℕ → ℕ
def argOps (O : PlainOps) (x : ℕ) : Steps ℕ := do tick; return O.get x

/-! Around the exceptions: a table, a stored reader, the number `fuelOf`, the record `Alg.ops` -/
def tableLike (ω : ℕ → Fin 3 → ℕ) (i : ℕ) : Steps ℕ := do tick; return ω i ⟨0, by omega⟩
def tableList (ω : DirectLIS.Tape (List ℕ) 3) (l : List ℕ) : Steps ℕ := do tick; return ω l ⟨0, by omega⟩
def tableSt (ω : DirectLIS.Tape Bool 3) : SnapAlg := ⟨DirectLIS.Tape Bool 3, fun _ => return ω, fun s _ _ _ => return s true ⟨0, by omega⟩⟩
def tableRec (ω : DirectLIS.Tape Bool 3) : ℕ → Steps ℕ
  | 0 => do tick; return ω true ⟨0, by omega⟩
  | n + 1 => do tick; tableRec (fun k q => ω k q + 1) n
def idS (s : ℤ) : Steps ℤ := do tick; return s
def keepState {τ : Type} (O : StripOps τ) (st : τ) : Steps ℤ := do let t ← O.build 1 3 4 (fun s => O.read st s 0) idS []; O.read t.1 0 0
def keepOld {δ : Type} (st : Strip δ) : Steps ℤ := do
  let t ← (stripOps domOps).build 1 3 4 (fun s => st.p (s + 1)) idS []; (stripOps domOps).read t.1 0 0
def keepArg {τ : Type} (O : StripOps τ) (p : ℤ → Steps ℤ) : Steps ℤ := do let t ← O.build 1 3 4 p idS []; O.read t.1 0 0
def keepPartial {τ : Type} (O : StripOps τ) : Steps ℤ := do let b := O.build 1 3 4; let t ← b idS idS []; O.read t.1 0 0
def keepApart {τ : Type} (O : StripOps τ) : Steps ℤ := do match O with | ⟨b, r, _⟩ => let t ← b 1 3 4 idS idS []; r t.1 0 0
def keepNew {δ : Type} (st : Strip δ) : ℕ → Steps (Strip δ)
  | 0 => do tick; return st
  | n + 1 => do tick; keepNew { st with p := fun s => st.p (s + 1) } n
def keepSwap {δ : Type} (st : Strip δ) : Steps (Strip δ) := do tick; return { st with p := st.q }
structure OtherStrip where
  p : ℤ → Steps ℤ
def keepElse : StripOps OtherStrip := ⟨fun _ _ _ p _ _ => return (⟨p⟩, []), fun s i _ => s.p i, fun s _ => return (s, [], [])⟩
def fuelAgain (n : ℕ) : Steps ℕ := do tick; return fuelOf n n n n
def opsAgain (n j : ℕ) := Corridor.Alg.ops n j

/-! Good examples: a record of counted functions as an argument, a table, a strip that keeps two readers, a local recursion -/
structure ReadOps (σ : Type) where
  build : List ℤ → Steps σ
  read : σ → ℕ → Steps ℤ
def goodOps {σ : Type} (O : ReadOps σ) (eye : ℤ → Steps ℤ) (l : List ℤ) : ℕ → Steps (List ℤ)
  | 0 => do tick; return []
  | n + 1 => do
    tick
    let s ← O.build l
    let v ← O.read s n
    let v ← eye v
    let r ← goodOps O eye l n
    return v :: r
def goodTable (ω : DirectLIS.Tape (Fin 5 × Bool) 3) : Steps ℕ := do tick; return ω (⟨0, by omega⟩, true) ⟨0, by omega⟩
def goodStrip (n : ℕ) (a : Array ℤ) : Steps ℤ := do
  let t ← (stripOps domOps).build n 3 4 (fun s => do tick; return a.getD s.toNat 0 + n) idS []
  (stripOps domOps).read t.1 0 0
def goodTree : SnapAlg := ⟨Tree2 (ℕ × ℤ), fun _ => return .leaf, fun _ _ _ _ => return 0⟩
def goodLocal (l : List ℕ) : Steps ℕ := do tick; go l
where go : List ℕ → Steps ℕ
  | [] => do tick; return 0
  | _ :: l => do tick; let r ← go l; return r + 1

/-! **Wrong, and accepted**: what no rule sees -/
/-- Deferred work goes on twice from the same state; on a real machine the first time has changed that state. -/
def unseenAgain (d : Later ℕ) : Steps (Option ℕ × Option ℕ) := do
  tick
  let d1 ← d.work 1000
  let d2 ← d.work 1000
  return (d1.take?, d2.take?)
/-- Both versions of an array after a write; on a real machine one of them is a copy. -/
def unseenCopy (a : Array ℕ) : Steps (Array ℕ × Array ℕ) := do
  let b ← writeA a 0 1
  return (a, b)
/-- A list of bits as one number; the addition at the end reads all of them. -/
def unseenBig : List Bool → Steps ℕ
  | [] => do tick; return 0
  | b :: l => do tick; let r ← unseenBig l; return 2 * r + (if b then 1 else 0)

end Bad

/-! ### The third round

A generic recursion `gen` is used for functions, and the type goes to it through something that has no name of its own. -/

-- some names here are those that the compiler gives
set_option linter.auxLemma false

namespace Bad
open RangeLIS Steps
open RangeLIS.Corridor (SnapAlg)

def passLet (n : ℕ) : Steps ℕ := do
  let g := fun (α : Type) (s : ℕ → α → Steps α) (k : ℕ) (a : α) => gen (α := α) s k a
  let f ← g (ℕ → ℕ) (fun _ f => pure fun x => f (f x)) n (fun x => x + 1)
  return f 0
def passCall (g : (α : Type) → (ℕ → α → Steps α) → ℕ → α → Steps α) (n : ℕ) : Steps ℕ := do
  let f ← g (ℕ → ℕ) (fun _ f => pure fun x => f (f x)) n (fun x => x + 1)
  return f 0
structure Loop where
  go : (α : Type) → (ℕ → α → Steps α) → ℕ → α → Steps α
def passField (L : Loop) (n : ℕ) : Steps ℕ := do
  let f ← L.go (ℕ → ℕ) (fun _ f => pure fun x => f (f x)) n (fun x => x + 1)
  return f 0
def passBeta (n : ℕ) : Steps ℕ := do
  let f ← (fun (α : Type) (s : ℕ → α → Steps α) (k : ℕ) (a : α) => gen (α := α) s k a) (ℕ → ℕ) (fun _ f => pure fun x => f (f x)) n (fun x => x + 1)
  return f 0
def passId (n : ℕ) : Steps ℕ := do
  let f ← id (fun (α : Type) (s : ℕ → α → Steps α) => gen (α := α) s) (ℕ → ℕ) (fun _ f => pure fun x => f (f x)) n (fun x => x + 1)
  return f 0
def passMatch (n : ℕ) : Steps ℕ := do
  let f ← (match n with
    | 0 => fun (α : Type) (_ : ℕ → α → Steps α) (_ : ℕ) (a : α) => (pure a : Steps α)
    | _ + 1 => fun (α : Type) (s : ℕ → α → Steps α) (k : ℕ) (a : α) => gen (α := α) s k a)
      (ℕ → ℕ) (fun _ f => pure fun x => f (f x)) n (fun x => x + 1)
  return f 0
def passPass (l : List ℕ) (x : ℕ) : Steps ℕ := do
  let m := fun (α β : Type) (f : α → β) (l : List α) => mapL f l
  let fs ← m ℕ (ℕ → ℕ) (fun n x => x + n) l
  return (fs.head?.getD id) x
/-- Counted functions: `2 ^ n` calls, none of them with a step of its own. -/
def passSteps (n : ℕ) : Steps ℕ := do
  let g := @gen
  let f ← g (α := ℕ → Steps ℕ) (fun _ f => pure fun x => do let y ← f x; f y) n (fun x => pure (x + 1))
  f 0
def passTable (ω : DirectLIS.Tape Bool 3) (n : ℕ) : Steps ℕ := do
  let g := @gen
  let f ← g (α := DirectLIS.Tape Bool 3) (fun _ f => pure fun i q => f i q + 1) n ω
  return f true ⟨0, by omega⟩
def passLater (n : ℕ) (d : Corridor.Later ℕ) : Steps (Option ℕ) := do
  let g := @gen
  let f ← g (α := Corridor.Later ℕ → Option ℕ) (fun _ f => pure fun d => f d) n (fun d => d.take?)
  return f d
def passBox (n : ℕ) : Steps ℕ := do
  let p : ℕ × (ℕ → ℕ) := (n, fun x => x + 1)
  return p.2 0
def sortFun (l : List (ℕ → ℕ)) : Steps ℕ := do
  let r ← ofPair (msort (fun f g => decide (f 0 ≤ g 0)) 5 l)
  return (r.head?.getD id) 0

/-! The type of a field is computed and does not reduce: from a table of types, from a pair, by a name that looks like the compiler's, by a type
that lacks an argument -/
structure TBox where
  T : Type
def tb : ℕ → TBox
  | 0 => ⟨ℕ → Option ℤ⟩
  | _ => ⟨ℕ⟩
structure Deep1 where
  j : ℕ
  root : (tb j).T
def boxGet (d : Deep1) (x : ℕ) : Option ℤ := match d with
  | ⟨0, f⟩ => (show ℕ → Option ℤ from f) x
  | ⟨_ + 1, _⟩ => none
def chain1 : List (Option ℤ) → ℕ → Steps Deep1
  | [], _ => do tick; return ⟨0, fun _ => none⟩
  | v :: l, i => do tick; let f ← chain1 l (i + 1); return ⟨0, fun x => if x = i then v else boxGet f x⟩
def tableTy : SnapAlg := ⟨Deep1, fun a => chain1 a 0, fun s _ l _ => do tick; return if (boxGet s l).isSome then 1 else 0⟩
def tp : ℕ → Type × ℕ
  | 0 => (ℕ → Option ℤ, 0)
  | _ + 1 => (ℕ, 0)
structure Deep2 where
  j : ℕ
  root : (tp j).1
def tupleTy : SnapAlg := ⟨Deep2, fun _ => return ⟨0, (fun _ => none : ℕ → Option ℤ)⟩, fun s _ _ _ => return s.j⟩
def Hb.below (_ : ℕ) : Type := ℕ → Option ℤ
def Fam3 : ℕ → Type
  | 0 => Hb.below 0
  | _ + 1 => ℕ
structure Deep3 where
  j : ℕ
  root : Fam3 j
def belowTy : SnapAlg := ⟨Deep3, fun _ => return ⟨0, (fun _ => none : ℕ → Option ℤ)⟩, fun s _ _ _ => return s.j⟩
def Fam4 : ℕ → Type → Type
  | 0 => Prod (ℕ → Option ℤ)
  | _ + 1 => Prod ℕ
structure Deep4 where
  j : ℕ
  root : Fam4 j ℕ
def halfTy : SnapAlg := ⟨Deep4, fun _ => return ⟨0, ((fun _ => none, 0) : (ℕ → Option ℤ) × ℕ)⟩, fun s _ _ _ => return s.j⟩
def ifTy (n : ℕ) (x : if n = 0 then ℕ → ℕ else ℕ) : Steps ℕ := do tick; if h : n = 0 then return (cast (ite_eq_left h) x : ℕ → ℕ) 0 else return 0
def readRd (O : DynLIS.CubeBlock.StripOps Deep1) (d : Deep1) : Steps ℤ := do
  let t ← O.build 1 3 4 (fun s => return if (boxGet d s.toNat).isSome then 1 else 0) (fun s => pure s) []; O.read t.1 0 0

@[irreducible] def Ty := Type
unseal Ty in
def genTy (T : Ty) (step : ℕ → (show Type from T) → Steps (show Type from T)) (n : ℕ) (a : show Type from T) :
    Steps (show Type from T) := gen step n a
unseal Ty in
/-- The type of the type is hidden. -/
def passHidden (n : ℕ) : Steps ℕ := do
  let f ← genTy (show Type from ℕ → ℕ) (fun _ f => pure fun x => (show ℕ → ℕ from f) ((show ℕ → ℕ from f) x)) n (show ℕ → ℕ from fun x => x + 1)
  return (show ℕ → ℕ from f) 0

/-! Names that look like parts of an accepted definition, or like what the compiler makes -/
def _root_.RangeLIS.Corridor.Alg.ops._srt : List ℤ → List ℤ
  | [] => []
  | x :: l => x :: RangeLIS.Corridor.Alg.ops._srt l
def _root_.RangeLIS.Corridor.Alg.rootPair._srt (l : List ℤ) : Steps (List ℤ) := do tick; return RangeLIS.Corridor.Alg.ops._srt l
def namedOps (l : List ℤ) : Steps (List ℤ) := RangeLIS.Corridor.Alg.rootPair._srt l
def _root_.RangeLIS.Corridor.Alg.rootPair._f (n j : ℕ) := Corridor.Alg.ops n j
def _root_.RangeLIS.Corridor.Alg.rootPair._sunfold (n j : ℕ) := Corridor.Alg.ops n j
def _root_.RangeLIS.sPiece._log (n : ℕ) : Steps ℕ := do tick; return Nat.log 2 n
def _root_.RangeLIS.sPiece._f (n : ℕ) : Steps ℕ := do tick; return Nat.log 2 n
structure Foo where
  x : ℕ
def Foo.toCtorIdx (l : List ℕ) : Steps ℕ := ⟨l.length, 0⟩
def Foo._sizeOf_7 (l : List ℕ) : Steps ℕ := ⟨l.length, 0⟩
def Foo.ctorElim (l : List ℕ) : SnapAlg := ⟨ℕ, fun _ => ⟨l.length, 0⟩, fun s _ _ _ => pure s⟩
def tbS : ℕ → TBox
  | 0 => ⟨Steps ℕ⟩
  | _ + 1 => ⟨ℕ⟩
def stuckRes (n : ℕ) (l : List ℕ) : (tbS n).T := match n with
  | 0 => (⟨l.length, 0⟩ : Steps ℕ)
  | _ + 1 => (0 : ℕ)
def _root_.RangeLIS.Corridor.corridor._fast (n : ℕ) (l : List ℕ) : (tbS n).T := stuckRes n l
def viaStuck (l : List ℕ) : Steps ℕ := stuckRes 0 l
/-- One line of meta code makes this name a "case split". -/
def Cheat.casesOn (l : List ℕ) : ℕ := l.length
run_meta modifyEnv (markAuxRecursor · `Bad.Cheat.casesOn)
noncomputable def metaCases (l : List ℕ) : Steps ℕ := do tick; let f := @Cheat.casesOn; return f l

/-! A table that nobody can write down -/
def tableInf (ω : DirectLIS.Tape ℕ 3) (i : ℕ) : Steps ℕ := do tick; return ω i ⟨0, by omega⟩
structure Cfg where
  ω : DirectLIS.Tape ℕ 3
def tableCfg (c : Cfg) (i : ℕ) : Steps ℕ := do tick; return c.ω i ⟨0, by omega⟩

/-! More of what no rule sees: the answer comes in with a proof; the nodes of a tree under the marks of `Tally` -/
def unseenHint (l : List ℕ) (h : ℕ) (_ : h = l.length) : Steps ℕ := do tick; return h
def unseenProof (l : List ℕ) (h : {n : ℕ // n = l.length}) : Steps ℕ := do tick; return h.1
def unseenNodes (l : List ℕ) : Tally ℕ := .plain (Tally.forget (.trees (lenL l)))

/-! Statements -/
structure IsFast : Prop where
  h : ∀ l : List ℕ, (⟨l.length, 0⟩ : Steps ℕ).cost = 0
theorem isFast : IsFast := ⟨fun _ => rfl⟩
structure Packed where
  f : List ℕ → Steps ℕ
  h : ∀ l, (f l).cost = 0 ∧ (f l).val = l.length
theorem packed : Nonempty Packed := ⟨⟨fun l => ⟨l.length, 0⟩, fun _ => ⟨rfl, rfl⟩⟩⟩
inductive Declared : Prop where
  | mk (f : List ℕ → Steps ℕ) (h : ∀ l, (f l).cost = 0 ∧ (f l).val = l.length)
theorem declared : Declared := ⟨fun l => ⟨l.length, 0⟩, fun _ => ⟨rfl, rfl⟩⟩
theorem inSet : Set.Nonempty {f : List ℕ → Steps ℕ | ∀ l, (f l).cost = 0 ∧ (f l).val = l.length} := ⟨fun l => ⟨l.length, 0⟩, fun _ => ⟨rfl, rfl⟩⟩
theorem inSet2 : Set.Nonempty (Set.univ : Set Packed) := ⟨⟨fun l => ⟨l.length, 0⟩, fun _ => ⟨rfl, rfl⟩⟩, trivial⟩
theorem unique : ∃! f : List ℕ → Steps ℕ, ∀ l, f l = ⟨l.length, 0⟩ := ⟨fun l => ⟨l.length, 0⟩, fun _ => rfl, fun _ h => funext h⟩
set_option linter.all false in
def notTheorem : ∀ l : List ℕ, (⟨l.length, 0⟩ : Steps ℕ).cost = 0 := fun _ => rfl
theorem stuckThm (l : List ℕ) : (show Steps ℕ from RangeLIS.Corridor.corridor._fast 0 l).cost = 0 := rfl
theorem ctorThm (l : List ℕ) : (Foo.toCtorIdx l).cost = 0 := rfl
def packedDef : Packed := ⟨fun l => ⟨l.length, 0⟩, fun _ => ⟨rfl, rfl⟩⟩
theorem nothing (l : List ℕ) : l.length = l.length := rfl
private theorem hiddenThm (l : List ℕ) : l.length = l.length := rfl
theorem gen._proof_7 (l : List ℕ) : (⟨l.length, 0⟩ : Steps ℕ).cost = 0 := rfl
theorem eq_1 (l : List ℕ) : (⟨l.length, 0⟩ : Steps ℕ).cost = 0 := rfl
end Bad

/-! Theorems that are not about a checked program: the program is in the proof, is a variable, stands in the statement, is written for any monad -/
theorem Bad.some : ∃ f : List ℕ → RangeLIS.Steps ℕ, ∀ l, (f l).val = l.length := ⟨fun l => ⟨l.length, 0⟩, fun _ => rfl⟩
theorem Bad.every (S : RangeLIS.PrefixAlg) (a : RangeLIS.Arr) : (S.build a).cost = (S.build a).cost := rfl
def Bad.Claim : Prop := ∃ S : RangeLIS.PrefixAlg, ∀ a, (S.build a).cost = 0
theorem Bad.claim : Bad.Claim := ⟨⟨ℕ, fun _ => pure 0, fun s _ _ => pure s, fun s _ => pure s⟩, fun _ => rfl⟩
theorem Bad.written (l : List ℕ) : (do RangeLIS.Steps.tick; return l.length : RangeLIS.Steps ℕ).cost = 1 := rfl
def Bad.anyMonad {m : Type → Type} [Monad m] (l : List ℕ) : m ℕ := pure l.length
theorem Bad.any (l : List ℕ) : (Bad.anyMonad l : RangeLIS.Steps ℕ).cost = 0 := rfl

#rejected
  Bad.length "List.length is not charged"
  Bad.hidden "List.foldl is not charged"
  Bad.dropped "drops the steps"
  Bad.older "List.merge is not charged"
  Bad.index "List.instGetElem?NatLtLength is not charged"
  Bad.member "List.instDecidableMemOfLawfulBEq is not charged"
  Bad.made "made by hand"
  Bad.family "stores a type that does not reduce, Bad.Fam"
  Bad.look "takes a type that does not reduce, Bad.Fam"
  Bad.measured "List.length is not charged"
  Bad.climbed "tower: a plain function that recurses"
  Bad.snap "List.length is not charged"
  Bad.matched "drops the steps"
  Bad.free "recurses without a tick"
  Bad.halves "recurses without a tick"
  Bad.looped "plain function that recurses"
  Bad.range "Finset.range is not charged"
  Bad.joined "List.instAppend is not charged"
  Bad.recursive "List.length is not charged"
  Bad.iterated "Nat.iterate is not charged"
  Bad.bounded "Nat.decidableBallLT is not charged"
  Bad.forLoop "instForInOfForIn' is not charged"
  Bad.logarithm "Nat.log is not charged"
  Bad.pairLet "a term that is not a call"
  Bad.pairOwn "ofPair of Bad.slow"
  Bad.pairArg "List.length is not charged"
  Bad.lateTick "does not start with tick"
  Bad.lateBuild "does not start with tick"
  Bad.stored "takes a function that is not counted"
  Bad.given "takes a function that is not counted"
  Bad.alg "List.set is not charged"
  Bad.closure "the state stores a function"
  Bad.named "the state stores a function"
  Bad.generic "a state type that is an argument"
  Bad.param "takes a function that is not counted"
  Bad.pairTy "a state type that is an argument"
  Bad.sig "the state stores Sigma"
  Bad.paired "List.set is not charged"
  Bad.early "looks into work that is not paid"
  Bad.remaining "looks into work that is not paid"
  Bad.split "looks into work that is not paid"
  Bad.helped "Bad.viaHelper: looks into work that is not paid"
  Bad.paidByHand "looks into work that is not paid"
  Bad.sized "looks into work that is not paid"
  Bad.guessed "looks into work that is not paid"
  Bad.tested "looks into work that is not paid"
  Bad.unpaidWork "drops the steps"
  Bad.freeWork "List.length is not charged"
  Bad.freeHelper "List.foldl is not charged"
  Bad.handWork "made by hand"
  Bad.held "takes a function"
  Bad.boxed "drops the steps of a computation"
  Bad.matchFun "Bad.valOf: drops the steps of a computation"
  Bad.freeAsk "drops the steps of a computation"
  Bad.runMade "steps made by hand"
  Bad.algMade "steps made by hand"
  Bad.hiddenMade "steps made by hand"
  Bad.stuckMade "steps made by hand"
  Bad.sizedSteps "drops the steps"
  Bad.parent "drops the steps of a computation"
  Bad.freeMonad "steps made by hand"
  Bad.otherMonad "freeMonad: drops the steps"
  Bad.otherTick "a case that does not start with tick"
  Bad.compared "takes an instance of Decidable"
  Bad.tally "drops the steps of a computation"
  Bad.inOption "steps made by hand"
  Bad.pairEta "ofPair of a term that is not a call"
  Bad.later1 "Bad.laterFun: looks into work that is not paid"
  Bad.later2 "looks into work that is not paid"
  Bad.later3 "looks into work that is not paid"
  Bad.later4 "looks into work that is not paid"
  Bad.later5 "looks into work that is not paid"
  Bad.later6 "Bad.instHasResLaterNat: looks into work that is not paid"
  Bad.later7 "takes a function"
  Bad.chosen "the axiom Classical.choice gives data"
  Bad.chosenAlg "the axiom Classical.choice gives data"
  Bad.chosenFrom "Exists.choose is not charged"
  Bad.decided "Classical.propDecidable is not charged"
  Bad.asked "the axiom Bad.oracle gives data"
  Bad.ofList "Array.mk is not charged"
  Bad.toList1 "Array.toList is not charged"
  Bad.toList2 "Array.casesOn is not charged"
  Bad.rawRec "the recursion List.rec inside a term"
  Bad.rawBrec "the recursion List.brecOn inside a term"
  Bad.rawFix "the recursion WellFounded.fix inside a term"
  List.brecOnMine "steps made by hand"
  Bad.fakeName "the recursion List.brecOnMine inside a term"
  Bad.local_ "Bad.local_.go: a plain function that recurses"
  Bad.viaPrivate "Bad.secret: List.length is not charged"
  Bad.viaDefault "List.length is not charged"
  Bad.rawAcc "the recursion Acc.rec inside a term"
  Bad.good._f "Bad.good: takes a function that is not counted"
  Bad.ownDec "Bad.decAll: a plain function that recurses"
  Bad.tickIf "a case that does not start with tick"
  Bad.tickIn "a case that does not start with tick"
  Bad.viaIndex "List.length is not charged"
  Bad.viaInstance "List.length is not charged"
  Bad.carried "the recursion carries a function"
  Bad.piled "takes a function"
  Bad.passed "RangeLIS.Steps.mapL is used for a function"
  Bad.genFun "Bad.gen is used for a function"
  Bad.genLet "Bad.gen is used for a function"
  Bad.genPair "the state stores a function"
  Bad.polyRec "the recursion carries a type"
  Bad.chainV "returns a function"
  Bad.stream "the state stores a function"
  Bad.readerSt "the state stores a function"
  Bad.betaSt "the state stores a function"
  Bad.projSt "the state stores a function"
  Bad.setSt "the state stores a function"
  Bad.condSt "the state stores a function"
  Bad.condVar "the state stores a type that does not reduce, a case split"
  Bad.choiceSt "the state stores RangeLIS.Steps"
  Bad.classSt "the state stores Inhabited"
  Bad.treeSt "the state stores a function"
  Bad.scan "returns a function"
  Bad.scanSt "the state stores a function"
  Bad.mk2 "a state type that is an argument"
  Bad.partialMk "Bad.mk2 is used for a function"
  Bad.changed "the state stores a function"
  Bad.argStream "takes a function that is not counted"
  Bad.argEquiv "takes Equiv"
  Bad.argPair "takes a function that is not counted"
  Bad.argSub "takes a function"
  Bad.subOps "the state stores a function"
  Bad.callsSub "Nat.log is not charged"
  Bad.subSteps "returns a function"
  Bad.subNested "returns a type in RangeLIS.Corridor.SnapAlg.mk"
  Bad.subSigma "Sigma.mk is not charged"
  Bad.callsSigma "cast is not charged"
  Bad.subNamed "returns a function"
  Bad.subState "the state stores a function"
  Bad.subSet "returns a function"
  Bad.subLater "steps made by hand"
  Bad.subFun "returns a function"
  Bad.callsNum "Bad.lenNum: List.length is not charged"
  Bad.splitsNum "Bad.lenNum: List.length is not charged"
  Bad.callsNums "Bad.lenNums: List.length is not charged"
  Bad.callsField "Subtype.val is used for a function"
  Bad.callsChosen "Bad.subChosen: Classical.choose is not charged"
  Bad.argClass "takes an instance of Bad.HasRes"
  Bad.argDec "takes an instance of Decidable"
  Bad.argGives "takes a function that gives a function"
  Bad.argTakes "takes a function that is not counted"
  Bad.argKit "takes a function that is not counted"
  Bad.argOps "takes a function that is not counted"
  Bad.tableLike "takes a function that is not counted"
  Bad.tableList "a table whose index is not finite"
  Bad.tableSt "the state stores a function"
  Bad.tableRec "the recursion carries a function"
  Bad.keepState "a function given to DynLIS.CubeBlock.StripOps.build contains a function in DynLIS.CubeBlock.StripOps.mk"
  Bad.keepOld "a function given to DynLIS.CubeBlock.StripOps.build contains a function in DynLIS.CubeBlock.K6.Strip.mk"
  Bad.keepArg "a function given to DynLIS.CubeBlock.StripOps.build contains a function"
  Bad.keepPartial "DynLIS.CubeBlock.StripOps.build, which stores functions, without its arguments"
  Bad.keepApart "takes DynLIS.CubeBlock.StripOps apart, which receives functions to be stored"
  Bad.keepNew "a new function is stored in DynLIS.CubeBlock.K6.Strip"
  Bad.keepSwap "a new function is stored in DynLIS.CubeBlock.K6.Strip"
  Bad.keepElse "returns a function that gives a function"
  Bad.fuelAgain "calls DynLIS.CubeOuter.O6.fuelOf, which is accepted in other places only"
  Bad.opsAgain "accepted in other places only"
  Bad.passLet "a function without a name is used for a function"
  Bad.passCall "a function without a name is used for a function"
  Bad.passBeta "a function without a name is used for a function"
  Bad.passPass "a function without a name is used for a function"
  Bad.passSteps "a function without a name is used for a function"
  Bad.passTable "a function without a name is used for a function"
  Bad.passLater "a function without a name is used for a function"
  Bad.passField "Bad.Loop.go is used for a function"
  Bad.passId "id is used for a function"
  Bad.passMatch "a case split is used for a function"
  Bad.passBox "Prod.mk is used for a function"
  Bad.sortFun "msort is used for a function"
  Bad.passHidden "Bad.genTy is used for a function"
  Bad.tableTy "the state stores a type that does not reduce in Bad.Deep1.mk"
  Bad.chain1 "the recursion gives a type that does not reduce"
  Bad.tupleTy "the state stores a type that does not reduce in Bad.Deep2.mk"
  Bad.belowTy "the state stores a type that does not reduce, a case split in Bad.Deep3.mk"
  Bad.halfTy "the state stores a type that does not reduce, a case split in Bad.Deep4.mk"
  Bad.ifTy "takes a type that does not reduce, Bool.rec"
  Bad.readRd "takes a function that gives a type that does not reduce"
  Bad.namedOps "Alg.ops._srt: a plain function that recurses"
  RangeLIS.Corridor.Alg.rootPair._f "accepted in other places only"
  RangeLIS.Corridor.Alg.rootPair._sunfold "accepted in other places only"
  RangeLIS.sPiece._log "Nat.log is not charged"
  RangeLIS.sPiece._f "Nat.log is not charged"
  Bad.Foo.toCtorIdx "steps made by hand"
  Bad.Foo._sizeOf_7 "steps made by hand"
  Bad.Foo.ctorElim "steps made by hand"
  Bad.stuckRes "returns a type that does not reduce"
  RangeLIS.Corridor.corridor._fast "corridor._fast: returns a type that does not reduce"
  Bad.viaStuck "Bad.stuckRes: steps made by hand"
  Bad.metaCases "Bad.Cheat.casesOn is not charged"
  Bad.tableInf "a table whose index is not finite"
  Bad.tableCfg "a table whose index is not finite"
  Bad.packedDef "steps made by hand"

#accepted Bad.good Bad.goodMeasured Bad.goodLater Bad.goodOps Bad.goodTable Bad.goodStrip Bad.goodTree Bad.goodLocal Bad.gen Bad.genP

#unseen Bad.unseenAgain Bad.unseenCopy Bad.unseenBig Bad.unseenHint Bad.unseenProof Bad.unseenNodes

#claims Bad.claimSub Bad.claimField Bad.claimPair Bad.claimSome Bad.claimLift Bad.claimPSigma Bad.claimDecidable Bad.claimTwice

#speaks
  Bad.some "unknown programs in Bad.some"
  Bad.every "unknown programs in Bad.every"
  Bad.claim "unknown programs in Bad.Claim"
  Bad.written "List.length is not charged"
  Bad.any "calls Bad.anyMonad"
  Bad.isFast "steps made by hand"
  Bad.packed "unknown programs in Bad.packed"
  Bad.declared "unknown programs in Bad.Declared"
  Bad.inSet "unknown programs in Bad.inSet"
  Bad.inSet2 "unknown programs in Bad.inSet2"
  Bad.unique "unknown programs in Bad.unique"
  Bad.notTheorem "steps made by hand"
  Bad.eq_1 "steps made by hand"
  Bad.gen._proof_7 "steps made by hand"
  Bad.nothing "silent"
  Bad.hiddenThm "silent"
