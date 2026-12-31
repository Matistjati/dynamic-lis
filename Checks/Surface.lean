module
/- `scripts/check.sh` runs this file without its first line. It reads proofs, and Lean does not allow that (or `#print axioms`) in a file that
begins with `module`. The line is there because every file of a project for the Palomar registry must have it. -/
public import RangeLIS
public import RangeLIS.Charges.Passes
public import RangeLIS.Charges.Static

/-!
# What a reader of each headline theorem has to read (computed, never typed)

For every theorem of `RangeLIS/Headline/`, the project definitions its **statement** depends on,
directly or through other definitions, in two lists:
* **claim**: what is being claimed. Everything reached without entering the algorithm.
* **algorithm**: which algorithm it is about, and where that algorithm counts. Everything reached only
  through the entry points named in `heads` below.

One line per definition: file, number of lines, name, fingerprint. The fingerprint is a hash of the elaborated
type and body (bound names excluded), so a definition that changes changes its line. The few compiler-made
constants whose definition is not in the same list are hashed together at its end. The hashes guard against
accidents, not against someone who looks for a collision. Proofs are not listed: Lean checks them. A different
number of lines with the same fingerprint is a changed comment.

Errors stop the file: an unknown theorem, a theorem of a claim's file that is not in `heads`, a non-standard
axiom, an entry point the statement does not use, a definition with `implemented_by` or `extern`, one that is
private, partial or opaque, or one from outside the library and Mathlib. One case is attributed to the wrong
row: in a mutual well-founded recursion, a change of a later function shows in the row of the first (the
library has none).
-/

open Lean Elab Command

namespace Surface

/-- The headline theorems and the entry points of the algorithm each one is about. -/
def heads : List (Name × List Name) := [
    (`RangeLIS.Headline.Corridor, [`RangeLIS.Corridor.corridor, `RangeLIS.Corridor.Wrap.build, `RangeLIS.Corridor.Wrap.assign, `RangeLIS.Corridor.Wrap.query, `RangeLIS.Corridor.Wrap.run, `RangeLIS.Corridor.Wrap.total, `RangeLIS.Corridor.Wrap.memory, `RangeLIS.Corridor.Wrap.fixed, `RangeLIS.Corridor.Wrap.rootPer]),
    (`RangeLIS.Headline.CorridorWorst, [`RangeLIS.Corridor.corridor, `RangeLIS.Corridor.Wrap.fixed, `RangeLIS.Corridor.Wrap.rootPer, `RangeLIS.Corridor.Worst.build, `RangeLIS.Corridor.Worst.assign, `RangeLIS.Corridor.Worst.query, `RangeLIS.Corridor.Worst.run, `RangeLIS.Corridor.Worst.memory, `RangeLIS.Corridor.Worst.phiS]),
    (`RangeLIS.Headline.CubeTime, [`DynLIS.CubeOuter.cubeOps]),
    (`RangeLIS.Headline.CubeTime_coins, [`DynLIS.CubeOuter.cubeOps]),
    (`RangeLIS.Headline.CubeWorst, [`DynLIS.CubeOuter.cubeSlow]),
    (`RangeLIS.Headline.CubeWorst_coins, [`DynLIS.CubeOuter.cubeSlow]),
    (`RangeLIS.Headline.CubeSpace, [`DynLIS.CubeOuter.cubeSpace, `DynLIS.CubeOuter.cubeSlow]),
    (`RangeLIS.Headline.CubeSpace_coins, [`DynLIS.CubeOuter.cubeSpace, `DynLIS.CubeOuter.cubeSlow]),
    (`RangeLIS.Headline.WholeLower_reduction, [`RangeLIS.Lower.Whole.rparityAlg, `RangeLIS.Lower.Whole.RAutoStruct.toRW]),
    (`RangeLIS.Headline.WholeLower, [`RangeLIS.Lower.Whole.rparityAlg, `RangeLIS.Lower.Whole.RAutoStruct.toRW]),
    (`RangeLIS.Headline.WholeLowerDet_reduction, [`RangeLIS.Lower.Whole.parityAlg, `RangeLIS.Lower.Whole.AutoStruct.toW]),
    (`RangeLIS.Headline.WholeLowerDet, [`RangeLIS.Lower.Whole.parityAlg, `RangeLIS.Lower.Whole.AutoStruct.toW]),
    (`RangeLIS.Headline.WholeLowerPaid_reduction, [`RangeLIS.Lower.Whole.wholeAlg]),
    (`RangeLIS.Headline.WholeLowerPaid, [`RangeLIS.Lower.Whole.wholeAlg]),
    (`RangeLIS.Headline.WholeLowerPaidRand_reduction, [`RangeLIS.Lower.Whole.rwholeAlg]),
    (`RangeLIS.Headline.WholeLowerPaidRand, [`RangeLIS.Lower.Whole.rwholeAlg]),
    (`RangeLIS.Headline.L1_reduction, [`RangeLIS.Lower.Infer.asmL1, `RangeLIS.Lower.Infer.omvChain]),
    (`RangeLIS.Headline.L1, [`RangeLIS.Lower.Infer.asmL1, `RangeLIS.Lower.Infer.omvChain]),
    (`RangeLIS.Headline.L2_reduction, [`RangeLIS.Lower.Infer.asmL2, `RangeLIS.Lower.Infer.omvChain]),
    (`RangeLIS.Headline.L2, [`RangeLIS.Lower.Infer.asmL2, `RangeLIS.Lower.Infer.omvChain]),
    (`RangeLIS.Headline.WholeLowerPaidParity_reduction, [`RangeLIS.Lower.Whole.rmasksAlg]),
    (`RangeLIS.Headline.WholeLowerPaidParity, [`RangeLIS.Lower.Whole.rmasksAlg]),
    (`RangeLIS.Headline.WholeLowerThreshold_reduction, [`RangeLIS.Lower.Whole.rthresholdAlg]),
    (`RangeLIS.Headline.WholeLowerThreshold, [`RangeLIS.Lower.Whole.rthresholdAlg]),
    (`RangeLIS.Headline.WholeLowerTapes_reduction, [`RangeLIS.Lower.Whole.rparityAlg]),
    (`RangeLIS.Headline.WholeLowerTapes, [`RangeLIS.Lower.Whole.rparityAlg]),
    (`RangeLIS.Headline.WholeLowerPaidParityTapes_reduction, [`RangeLIS.Lower.Whole.rmasksAlg]),
    (`RangeLIS.Headline.WholeLowerPaidParityTapes, [`RangeLIS.Lower.Whole.rmasksAlg]),
    (`RangeLIS.Headline.WholeLowerThresholdTapes_reduction, [`RangeLIS.Lower.Whole.rthresholdAlg]),
    (`RangeLIS.Headline.WholeLowerThresholdTapes, [`RangeLIS.Lower.Whole.rthresholdAlg]),
    (`RangeLIS.Headline.BelowHalf, [`RangeLIS.BelowHalf.Frame.rangeLisS, `RangeLIS.BelowHalf.Frame.epochS, `RangeLIS.BelowHalf.Frame.index, `RangeLIS.BelowHalf.Frame.startF, `RangeLIS.BelowHalf.buildS]) ]

def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

def isProject (env : Environment) (n : Name) : Bool :=
  match moduleOf env n with
  | some m => m.getRoot == `RangeLIS || m.getRoot == `DynLIS
  | none => false

/-- The constants a declaration is made of. A proof counts by its statement only. -/
def parts (env : Environment) (n : Name) : List Name :=
  match env.find? n with
  | some (.defnInfo d) => (d.type.getUsedConstants ++ d.value.getUsedConstants).toList
  | some (.opaqueInfo d) => (d.type.getUsedConstants ++ d.value.getUsedConstants).toList
  | some (.inductInfo i) => i.type.getUsedConstants.toList ++ i.ctors
  | some (.recInfo r) => r.getMajorInduct :: r.type.getUsedConstants.toList
  | some c => c.type.getUsedConstants.toList
  | none => []

/-- Everything reachable from `todo` inside the project, not looking inside `stop`. -/
partial def reach (env : Environment) (stop : NameSet) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n || !isProject env n then reach env stop rest seen
    else if stop.contains n then reach env stop rest (seen.insert n)
    else reach env stop (parts env n ++ rest) (seen.insert n)

/-- Structural hash of a term. `Expr.hash` keeps a number only modulo `2^64`, so numbers go in by name. -/
def hashE (e : Expr) : UInt64 :=
  (e.replace fun
    | .lit (.natVal n) => some (.const (.str .anonymous s!"literal {n}") [])
    | _ => none).hash

/-- Structural hash of a declaration: its type and, for definitions, its body; for a data type or a
structure, the names and types of its constructors. -/
def fingerprint (env : Environment) (c : ConstantInfo) : UInt64 :=
  match c with
  | .inductInfo i => i.ctors.foldl (fun h k => mixHash h (mixHash (hash k)
      (((env.find? k).map fun c => hashE c.type).getD 0))) (hashE i.type)
  | .defnInfo d => mixHash (hashE d.type) (hashE d.value)
  | .opaqueInfo d => mixHash (hashE d.type) (hashE d.value)
  | _ => hashE c.type

def hex (h : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 h.toNat)
  (String.ofList (List.replicate (16 - s.length) '0') ++ s).drop 8 |>.toString

structure Row where
  file : String
  line : Nat
  len : Nat
  name : Name
  hash : UInt64

/-- Is `n` made by the compiler (a constructor, projection, recursor, matcher, body of a recursion, …)? -/
def isAux (env : Environment) (n : Name) : Bool :=
  n.isInternalDetail || (env.find? n matches some (.ctorInfo _)) || env.isProjectionFn n ||
    isAuxRecursor env n || isNoConfusion env n

/-- The definition of `named` that the compiler-made `n` belongs to: its nearest prefix there. -/
def ownerOf (named : NameSet) : Name → Option Name
  | .anonymous => none
  | .str p _ | .num p _ => if named.contains p then some p else ownerOf named p

/-- The rows to read, and the number and joint hash of the compiler-made constants of `names` whose
definition is not in `names`. The body of a recursive definition and its matchers are compiler-made
constants of their own (`foo._f`, `foo._unary`, `foo.match_1`): they are hashed into the row of `foo`. -/
def rows (names : List Name) : CoreM (Array Row × Nat × UInt64) := do
  let env ← getEnv
  let mut named : Array (Name × DeclarationRanges) := #[]
  let mut aux : Array Name := #[]
  for n in names do
    let some c := env.find? n | continue
    if c matches .thmInfo _ then continue
    if c matches .recInfo _ then continue
    match (← findDeclarationRanges? n), isAux env n with
    | some r, false => named := named.push (n, r)
    | _, _ => aux := aux.push n
  let namedSet : NameSet := named.foldl (fun s x => s.insert x.1) {}
  let print := fun n => ((env.find? n).map (fingerprint env)).getD 0
  let mut own : NameMap UInt64 := {}
  let mut rest : Nat := 0
  let mut joint : UInt64 := 7
  for a in aux.qsort (fun a b => a.toString < b.toString) do
    let h := mixHash (hash a) (print a)
    match ownerOf namedSet a with
    | some o => own := own.insert o (mixHash ((own.find? o).getD 7) h)
    | none => rest := rest + 1; joint := mixHash joint h
  let mut out : Array Row := #[]
  for (n, r) in named do
    let file := ((moduleOf env n).getD .anonymous).toString.replace "RangeLIS." ""
    out := out.push ⟨file, r.range.pos.line, r.range.endPos.line + 1 - r.range.pos.line, n,
      mixHash (print n) ((own.find? n).getD 7)⟩
  let sorted := out.qsort fun a b => a.file < b.file || (a.file == b.file && a.line < b.line)
  return (sorted, rest, joint)

def pad (s : String) (k : Nat) : String := s ++ String.ofList (List.replicate (k - s.length) ' ')
def padL (s : String) (k : Nat) : String := String.ofList (List.replicate (k - s.length) ' ') ++ s

def render (title : String) (names : List Name) : CoreM (String × Nat × Nat) := do
  let (rs, na, ha) ← rows names
  let total : Nat := rs.foldl (fun acc r => acc + r.len) 0
  let mut s := s!"  {title}: {rs.size} definitions, {total} lines\n"
  for r in rs do
    s := s ++ s!"    {pad r.file 24}{padL (toString r.len) 4}  {pad (r.name.toString.replace "RangeLIS." "") 44} {hex r.hash}\n"
  s := s ++ s!"    compiler-made, of definitions not in this list: {na}, {hex ha}\n"
  return (s, rs.size, total)

/-- Lemmas in files of final theorems, used only in their proofs. -/
def helpers : List Name := [`RangeLIS.Headline.BelowHalf_parts]

elab "#surface" : command => liftCoreM do
  let env ← getEnv
  -- every theorem in the file of a claim must be listed
  let support := [`RangeLIS.Headline.Model, `RangeLIS.Headline.Proofs, `RangeLIS.Headline.R3Struct]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`RangeLIS.Headline).isPrefixOf m && !support.contains m then
      for c in d.constants do
        if (c matches .thmInfo _) && !c.name.isInternalDetail && !(heads.any fun h => h.1 == c.name) && !helpers.contains c.name then
          throwError "{c.name} is not in `heads`"
  let mut summary := ""
  let mut body := ""
  for (n, entry) in heads do
    let some c := env.find? n | throwError "no theorem {n}"
    unless c matches .thmInfo _ do throwError "{n} is not a theorem"
    for a in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} uses the axiom {a}"
    let stop : NameSet := entry.foldl (fun s e => s.insert e) {}
    let claim := reach env stop c.type.getUsedConstants.toList {}
    for e in entry do
      unless claim.contains e do throwError "{n} does not use the entry point {e}"
    let all := reach env {} c.type.getUsedConstants.toList {}
    for x in n :: all.toList do
      if (env.find? x matches some (.opaqueInfo _)) || isPrivateName x then
        throwError "{x} is private, partial or opaque: no row shows its body"
      for y in parts env x do
        if let some m := moduleOf env y then
          unless [`RangeLIS, `DynLIS, `Init, `Std, `Lean, `Batteries, `Mathlib].contains m.getRoot do
            throwError "{x} uses {y} from {m}, which no row shows"
      if (Compiler.getImplementedBy? env x).isSome || isExtern env x then
        throwError "{x} is evaluated by other code than its definition"
    let (s1, k1, l1) ← render "claim" (claim.toList.filter fun x => !stop.contains x)
    let (s2, k2, l2) ← render "algorithm" (all.toList.filter fun x => !claim.contains x || stop.contains x)
    let short := n.toString.replace "RangeLIS.Headline." ""
    let ents := ", ".intercalate (entry.map fun e => e.toString.replace "RangeLIS." "")
    summary := summary ++ s!"{pad short 14} claim {padL (toString k1) 3} definitions {padL (toString l1) 4} lines; \
      algorithm {padL (toString k2) 3} definitions {padL (toString l2) 4} lines\n"
    body := body ++ s!"\n== {short}  statement {hex (hashE c.type)}  entry points: {ents}\n{s1}{s2}"
  logInfo m!"HEADLINE SURFACES (standard axioms only)\n{summary}{body}"

end Surface

#surface
