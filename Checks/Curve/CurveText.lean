import RangeLIS.Curve.All
import Lean.Util.CollectAxioms

/-! What is proved about the whole curve, for `Checks/Curve/check_curve.sh`, which compares the output with `Checks/Curve/curve.ref`.
1. The statement and the axioms of every final theorem, and of every theorem that the paper's table names (`Checks/Curve/curve_names.txt`).  An axiom that is not one of the three standard ones is an error.
2. The definitions of this project on which these statements rest, directly or through other definitions, each with a hash of its body: if one of them changes, the meaning of a statement may have changed. -/

open Lean Meta Elab Command

namespace RangeLIS.Checks.Curve

def ours (env : Environment) (c : Name) : Bool := match env.getModuleIdxFor? c with
  | some i => let r := (env.header.moduleNames[i.toNat]!).getRoot; r == `RangeLIS || r == `DynLIS || r == `WaveLIS
  | none => false

partial def below (env : Environment) (todo : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut q := todo
  while !q.isEmpty do
    let n := q.back!; q := q.pop
    if seen.contains n || !ours env n then continue
    let some c := env.find? n | continue
    if c matches .thmInfo _ then continue
    seen := seen.insert n
    for u in c.type.getUsedConstants do q := q.push u
    if let some v := c.value? then for u in v.getUsedConstants do q := q.push u
    if let .inductInfo i := c then for x in i.ctors do q := q.push x
  return seen

run_cmd liftTermElabM do
  let env ← getEnv
  let mut stmts : Array Name := #[]
  let mut n := 0
  for l in ← IO.FS.lines "Checks/Curve/curve_names.txt" do
    if l.startsWith "#" || l.trimAscii.toString.isEmpty then continue
    let c := (l.trimAscii.toString.splitOn " ").head!.toName
    let some i := env.find? c | throwError "there is no {c}"
    unless i matches .thmInfo _ do throwError "{c} is not a theorem"
    let ax ← collectAxioms c
    for a in ax do unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{c} uses the axiom {a}"
    let t ← withOptions (fun o => (o.set `pp.width (160 : Nat)).set `pp.deepTerms true |>.set `pp.maxSteps (100000 : Nat)) (ppExpr i.type)
    logInfo m!"{c} :\n{t.pretty 160}"
    stmts := stmts ++ i.type.getUsedConstants
    n := n + 1
  let S := below env stmts
  let mut lines : Array String := #[]
  for d in S do
    if d.isInternalDetail then continue
    let some c := env.find? d | continue
    lines := lines.push s!"{d} {hash (c.type, c.value?)}"
  logInfo m!"DEFINITIONS {lines.size}\n{"\n".intercalate (lines.qsort (· < ·)).toList}"
  logInfo m!"{n} theorems, no axioms but propext, Classical.choice, Quot.sound"

end RangeLIS.Checks.Curve
