import RangeLIS.Machine.All

/-! What a reader of the machine theorems must trust. On the machine with pairs: every definition of `RangeLIS/Machine/Statement.lean`, `CubeFinal.WholeLIS`, `BelowRoom.BelowHalfLIS`, and `IntervalLISTime`. On the word RAM: every
definition of `Ram.lean`, `RamIO.lean`, `RamStatement.lean`, `RamStatementWhole.lean` and `RamStatementBelow.lean`, and of `Statement.lean` only the parts about data, the problem and the bounds. Then the theorems, with their axioms.
`scripts/check_machine.sh` compares the output with `Checks/machine.ref`; a difference is a change of the trusted surface. Four tests can fail by themselves: a definition of one of
these six files that is not printed here; a statement that uses a definition of this project from another file; a declaration of these files that is an axiom (`native_decide` makes one) or uses `sorryAx`; and a theorem below with
an axiom that is not one of the three standard ones. -/

set_option pp.oneline false

/-! ### The machine -/
#print RangeLIS.Final.Word
#print RangeLIS.Final.Heap
#print RangeLIS.Final.Machine
#print RangeLIS.Final.State
#print RangeLIS.Final.Heap.at
#print RangeLIS.Final.State.get
#print RangeLIS.Final.cons
#print RangeLIS.Final.arith
#print RangeLIS.Final.prim
#print RangeLIS.Final.step
#print RangeLIS.Final.steps
#print equations RangeLIS.Final.steps
#print RangeLIS.Final.Within
#print RangeLIS.Final.Runs

/-! ### Data -/
#print RangeLIS.Final.Tree
#print RangeLIS.Final.Tree.load
#print equations RangeLIS.Final.Tree.load
#print RangeLIS.Final.Tree.Fits
#print equations RangeLIS.Final.Tree.Fits
#print RangeLIS.Final.cell
#print RangeLIS.Final.listOf
#print equations RangeLIS.Final.listOf
#print RangeLIS.Final.Op
#print RangeLIS.Final.Op.tree
#print RangeLIS.Final.Op.Ok

/-! ### The problem -/
#print RangeLIS.Final.lis
#print RangeLIS.Final.update
#print RangeLIS.Final.answer

/-! ### A run -/
#print RangeLIS.Final.Event
#print RangeLIS.Final.Run
#print equations RangeLIS.Final.Run
#print RangeLIS.Final.Play
#print RangeLIS.Final.Correct
#print equations RangeLIS.Final.Correct
#print RangeLIS.Final.Op.isAssign
#print RangeLIS.Final.Each
#print RangeLIS.Final.Amortised

/-! ### The statements, with the types of the numbers: `n ^ (1 / 3)` would be `1` for an exponent in `ℕ`. All are proved below. The first is `IntervalLIS`, and `IntervalLISTime` is
the same without its bound for memory. The second is `CubeFinal.WholeLIS`: the LIS of the whole array. The third is `BelowRoom.BelowHalfLIS`: both operations in `n^(4/9)`. -/
set_option pp.numericTypes true
#print RangeLIS.Final.bits
#print RangeLIS.Final.IntervalLIS
#print RangeLIS.Machine.CubeFinal.WholeLIS
#print RangeLIS.Machine.BelowRoom.BelowHalfLIS
#print RangeLIS.Machine.Top.IntervalLISTime
set_option pp.numericTypes false

/-! ### The word RAM -/
#print RangeLIS.Ram.Reg
#print RangeLIS.Ram.Instr
#print RangeLIS.Ram.Program
#print RangeLIS.Ram.Size
#print RangeLIS.Ram.State
#print RangeLIS.Ram.set
#print RangeLIS.Ram.State.put
#print RangeLIS.Ram.step
#print RangeLIS.Ram.steps
#print equations RangeLIS.Ram.steps
#print RangeLIS.Ram.Halts
#print RangeLIS.Ram.State.Words

/-! ### Its input, operations and answers -/
#print RangeLIS.Ram.sign
#print RangeLIS.Ram.opRegs
#print RangeLIS.Ram.Run
#print equations RangeLIS.Ram.Run
#print RangeLIS.Ram.entry
#print RangeLIS.Ram.input
#print RangeLIS.Ram.Play

/-! ### The first theorem on the word RAM -/
set_option pp.numericTypes true
#print RangeLIS.Ram.IntervalLIS
set_option pp.numericTypes false
#check @RangeLIS.Ram.intervalLIS
#check @RangeLIS.Ram.intervalLIS_words
#print RangeLIS.Ram.First.program
#check @RangeLIS.Ram.First.program_words
#check @RangeLIS.Ram.First.table
#check @RangeLIS.Ram.Rc.exists_ram
#print axioms RangeLIS.Ram.intervalLIS

/-! ### The second theorem on the word RAM; `Second.Claim` is its body, for one program and one constant -/
set_option pp.numericTypes true
#print RangeLIS.Ram.WholeLIS
#print RangeLIS.Ram.Second.Claim
set_option pp.numericTypes false
#print RangeLIS.Ram.Second.ramC
#check @RangeLIS.Ram.wholeLIS
#print RangeLIS.Ram.Second.program
#check @RangeLIS.Ram.Second.explicit
#check @RangeLIS.Ram.Second.table
#print axioms RangeLIS.Ram.wholeLIS

/-! ### The third theorem on the word RAM; `Third.Claim` is its body, for one program and three numbers -/
set_option pp.numericTypes true
#print RangeLIS.Ram.BelowHalfLIS
#print RangeLIS.Ram.Third.Claim
set_option pp.numericTypes false
#check @RangeLIS.Ram.belowHalfLIS
#check @RangeLIS.Ram.Third.explicit
#check @RangeLIS.Ram.Third.numbers
#print RangeLIS.Ram.Third.program
#print RangeLIS.Ram.Third.programOf
#print RangeLIS.Ram.Rc.mark
#print RangeLIS.Ram.Rc.fillW
#check @RangeLIS.Ram.Third.program_eq
#check @RangeLIS.Ram.Third.program_numbers
#check @RangeLIS.Ram.Third.table
set_option pp.numericTypes true in
#check @RangeLIS.Ram.paper_form
#print axioms RangeLIS.Ram.belowHalfLIS
#print axioms RangeLIS.Ram.Third.numbers
#print axioms RangeLIS.Ram.Third.program_numbers
#print axioms RangeLIS.Ram.paper_form

/-! ### The third theorem on the machine with pairs -/
#check @RangeLIS.Machine.BelowJoin.below_lis
#print axioms RangeLIS.Machine.BelowJoin.below_lis

/-! ### The second theorem on the machine with pairs -/
#check @RangeLIS.Machine.CubeFinal.whole_lis
#print axioms RangeLIS.Machine.CubeFinal.whole_lis

/-! ### The first theorem on the machine with pairs -/
#check @RangeLIS.Machine.Space.intervalLIS
#print axioms RangeLIS.Machine.Space.intervalLIS

/-! ### The theorem about time only, which uses nothing about memory; it also follows from the first -/
#check @RangeLIS.Machine.Top.IntervalLIS_time
#check @RangeLIS.Machine.Top.time_of_full
#print axioms RangeLIS.Machine.Top.IntervalLIS_time
#print axioms RangeLIS.Machine.Top.time_of_full

/-! ### The numbers of the run, without `ε` -/
#print RangeLIS.Machine.Top.prepN
#print RangeLIS.Machine.Top.assignN
#print RangeLIS.Machine.Top.queryN
#print RangeLIS.Machine.Top.pairsN
#print RangeLIS.Machine.Top.between
#print RangeLIS.Corridor.Phi
#print RangeLIS.Corridor.lg
#check @RangeLIS.Machine.Top.explicit_run
#check @RangeLIS.Machine.Top.pairs_sq
#check @RangeLIS.Machine.Top.interval_numbers

/-! ### What the statement means: first the definitions that these theorems use -/
#print RangeLIS.Final.Increasing
#print RangeLIS.Final.after
#print RangeLIS.Final.PlayTo
#print RangeLIS.Final.Word.Ok
#print RangeLIS.Final.Fine
#print RangeLIS.Final.Word.Rel
#print RangeLIS.Final.Same
#print RangeLIS.Final.Alike
#print RangeLIS.Final.Seen
#print RangeLIS.Final.Agree
#print RangeLIS.Final.OneQuery
#print RangeLIS.Final.double
#check @RangeLIS.Final.answer_isGreatest
#check @RangeLIS.Final.correct_iff
#check @RangeLIS.Final.Run.unique
#check @RangeLIS.Final.step_local
#check @RangeLIS.Final.PlayTo.fine
#check @RangeLIS.Final.addresses
#check @RangeLIS.Final.steps_rename
#check @RangeLIS.Final.size_le
#check @RangeLIS.Final.must_read
#check @RangeLIS.Final.no_free_preprocessing
#check @RangeLIS.Final.answer_full

/-! ### Tests that can fail -/

open Lean

/-- The constants that a module declares. -/
def constsOf (env : Environment) (m : Name) : Array Name := ((env.getModuleIdx? m).map fun i => env.header.moduleData[i.toNat]!.constNames).getD #[]

-- Everything that the six files with definitions declare is printed above, or lies in the source text of something that is (constructors, fields, and what Lean makes by itself).
run_cmd do
  let env ← getEnv
  let shown := (← IO.FS.readFile "Checks/Machine.lean").splitOn "\n" |>.filterMap fun l => if l.startsWith "#print RangeLIS." then some (l.drop 7).toString.toName else none
  for (file, least, declared) in [("Statement", 28, 98), ("Ram", 11, 50), ("RamIO", 6, 6), ("RamStatement", 1, 1), ("RamStatementWhole", 1, 1), ("RamStatementBelow", 1, 1)] do
    let all := constsOf env (`RangeLIS.Machine ++ file.toName)
    let printed := shown.toArray.filter all.contains
    let ranges ← printed.filterMapM fun c => return (← findDeclarationRanges? c).map (·.range)
    let mut n : Nat := 0
    for c in all do
      let some r := (← findDeclarationRanges? c).map (·.range) | continue
      n := n + 1
      unless ranges.any fun q => q.pos.line ≤ r.pos.line && r.endPos.line ≤ q.endPos.line do throwError "{c} is not printed"
    if printed.size < least || n < declared then throwError "{file}: only {printed.size} printed, {n} declared"
    logInfo m!"all {printed.size} definitions and types of {file}.lean are printed"

/-- The first definition of this project that `c` uses and that is in none of `files`, and the number of definitions that were looked at. Proofs are left out: they do not change what a statement says. -/
def outside (env : Environment) (c : Name) (files : List Name) : Option (Name × Name) × Nat := Id.run do
  let mut todo := [c]
  let mut seen : NameSet := {}
  let mut n : Nat := 0
  while true do
    let x :: rest := todo | break
    todo := rest
    if seen.contains x then continue
    seen := seen.insert x
    let some i := env.find? x | continue
    if i matches .thmInfo _ then continue
    let some m := env.getModuleIdxFor? x | continue
    let file := env.header.moduleNames[m.toNat]!
    -- Mathlib and Lean do not use definitions of this project
    if [`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets, `ImportGraph, `LeanSearchClient].contains file.getRoot then continue
    n := n + 1
    unless x == c || files.contains file do return (some (x, file), n)
    let ctors := match i with | .inductInfo t => t.ctors | _ => []
    todo := i.type.getUsedConstants.toList ++ (((i.value? (allowOpaque := true)).map (·.getUsedConstants.toList)).getD []) ++ ctors ++ todo
  return (none, n)

-- The statements use no definition of this project from other files than these: what a reader must trust is there. Control: without the files of the RAM the test fails for `Ram.WholeLIS` and `Ram.BelowHalfLIS`.
run_cmd do
  let env ← getEnv
  let machine := [`RangeLIS.Machine.Statement]
  let ram := [`RangeLIS.Machine.Statement, `RangeLIS.Machine.Ram, `RangeLIS.Machine.RamIO]
  for (c, files) in [(`RangeLIS.Final.IntervalLIS, machine), (`RangeLIS.Machine.CubeFinal.WholeLIS, machine), (`RangeLIS.Machine.BelowRoom.BelowHalfLIS, machine), (`RangeLIS.Ram.IntervalLIS, ram), (`RangeLIS.Ram.WholeLIS, ram), (`RangeLIS.Ram.BelowHalfLIS, ram)] do
    match outside env c files with
    | (some (x, file), _) => throwError "{c} uses {x}, which is in {file}"
    | (none, n) =>
      if n < 10 then throwError "{c}: only {n} definitions"
      logInfo m!"{c} uses only definitions of {files}"
  for c in [`RangeLIS.Ram.WholeLIS, `RangeLIS.Ram.BelowHalfLIS] do if (outside env c machine).1.isNone then throwError "the control is not found: {c}"

-- No declaration of these files is an axiom, and none has a missing proof.
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames.filter fun m => (`RangeLIS.Machine).isPrefixOf m
  let mut n : Nat := 0
  for m in mods do for c in constsOf env m do
    let some i := env.find? c | continue
    n := n + 1
    if i matches .axiomInfo _ then throwError "{c} is an axiom"
    let used := i.type.getUsedConstants ++ ((i.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    if used.contains ``sorryAx then throwError "{c} uses sorryAx"
  if mods.size < 374 || n < 10000 then throwError "only {n} declarations in {mods.size} modules"
  logInfo m!"no declaration in {mods.size} modules is an axiom or uses sorryAx"

-- The axioms of the theorems that are checked above.
run_cmd do
  let names := (← IO.FS.readFile "Checks/Machine.lean").splitOn "\n" |>.filterMap fun l => if l.startsWith "#check @" then some (l.drop 8).toString.toName else none
  for c in names do for a in ← collectAxioms c do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{c} uses the axiom {a}"
  if names.length < 29 then throwError "only {names.length} theorems"
  logInfo m!"{names.length} theorems use no axioms but propext, Classical.choice, Quot.sound"
