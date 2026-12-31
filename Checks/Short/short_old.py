"""The checker of Checks/Curve/curve_old.lean for the programs of the short proof (RangeLIS/Short).  Run in the root of the project, after short_modules.py:
   python3 Checks/Short/short_old.py OUT GROUP TESTFILE|-      GROUP: number of the line of .lake/short_groups; TESTFILE: planted programs, otherwise all programs of the group are read
The rules are those of curve_old.lean; only the roots differ, and there is one command more. It changes its text in the places below; a place that is not found exactly as often as expected stops it."""
import sys
out, grp, test = sys.argv[1], int(sys.argv[2]), sys.argv[3]
t = open('Checks/Curve/curve_old.lean').read()
def rep(a, b, n):
    global t
    assert t.count(a) == n, (t.count(a), a); t = t.replace(a, b)
rep('(`RangeLIS.Curve).isPrefixOf n', '(`RangeLIS.Short).isPrefixOf n', 1)
# second command, `#old_real`: the true writes, and who reaches them; its complaints have an R before the kind
rep('end OldState', '''elab "#old_real" : command => liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) do
  let (L, s) ← run [] true true
  let env ← getEnv
  let seen := [`RangeLIS.PaperText.Below.innerT, `RangeLIS.Short.lowKit, `RangeLIS.Short.Query.theAsker, `RangeLIS.Short.Leaf.leaf, `RangeLIS.Short.Clock.groupWith].map fun n => s!"SEEN {n} {L.contains n}"
  logInfo ("\\n".intercalate seen)
  let mut has : Array Name := #[]
  for n in L do
    let vs := [n, n ++ `_f, n ++ `_unary, n ++ `_unary._f].filterMap fun m => (env.find? m).bind (·.value?)
    if vs.any fun v => (v.find? fun e => prims.any (fun q => e.isConstOf q.1) || (e.isAppOfArity ``HAppend.hAppend 6 && e.getAppArgs[0]!.isAppOf ``Array)).isSome then has := has.push n
  -- from which definition of the short proof is a writer reached?  a shortest chain of calls
  let mut chains : Array String := #[]
  let calls := L.map fun n => (n, ((env.find? n).bind (·.value?)).elim #[] fun v => v.getUsedConstants)
  for w in has do
    let mut lvl : Array (Name × List Name) := #[(w, [w])]
    let mut old : NameSet := NameSet.empty.insert w
    let mut found := (`RangeLIS.Short).isPrefixOf w
    let mut steps := 0
    while !found && !lvl.isEmpty && steps < 40 do
      steps := steps + 1
      let mut nxt := #[]
      for (n, us) in calls do
        if old.contains n || found then continue
        if let some (_, c) := lvl.find? fun x => us.contains x.1 then
          old := old.insert n; nxt := nxt.push (n, n :: c)
          if (`RangeLIS.Short).isPrefixOf n then found := true; chains := chains.push s!"CHAIN {" > ".intercalate ((n :: c).map toString)}"
      lvl := nxt
    if !found then chains := chains.push s!"CHAIN none for {w}"
  logInfo ("\\n".intercalate chains.toList)
  logInfo s!"OLDREAL {L.size} definitions, {has.size} name a write, {s.eats.size} write an argument\\n{"\\n".intercalate (has.toList.map fun n => s!"NAMES {n}")}\\n{"\\n".intercalate (s.eats.toList.map fun (n, a) => s!"REAL {n}: {", ".intercalate (a.toList.map fun (i, p) => s!"{i}.{".".intercalate (p.map toString)}")}")}\\n{"\\n".intercalate ((s.msgs.qsort (· < ·)).toList.map ("R" ++ ·))}"
end OldState''', 1)
# roots: also the records of programs (`leaf`, `lowKit`, `theAsker`, …), not only what returns `Steps`
rep('if ← forallTelescope c.type fun _ t => return t.getAppFn.isConstOf `RangeLIS.Steps then rs := n :: rs', 'rs := n :: rs', 1)
imp = open('.lake/short_groups').read().splitlines()[grp].split()
body = '#old all\n#old_real\n' if test == '-' else open(test).read()
open(out, 'w').write('\n'.join('import ' + m for m in imp) + '\n' + t + '\n' + body)
