"""The checker of Checks/Curve/curve_old.lean for the programs that paper 1 names.  Run in the root of the project:
   python3 -B Checks/Paper/paper_old.py OUT all|real|TESTFILE      all: the complaints; real: the same, but only the true writes in place count; TESTFILE: planted programs
The programs: all definitions in the statements of the theorems of Checks/Paper/paper1_labels.txt and of `HEAD`, also inside of definitions of propositions, and all that they reach.
The rules are those of curve_old.lean; only the command with the roots is added; a place that is not found exactly as often as expected stops it."""
import sys
HEAD = [('RangeLIS.Headline.' + f, n) for f, ns in (('Corridor', ['Corridor']), ('CorridorWorst', ['CorridorWorst']), ('CubeTime', ['CubeTime', 'CubeTime_coins']), ('CubeWorst', ['CubeWorst', 'CubeWorst_coins']),
                                                    ('CubeSpace', ['CubeSpace', 'CubeSpace_coins'])) for n in ns]   # the table of the paper; not the lower bound
out, mode = sys.argv[1], sys.argv[2]
t = open('Checks/Curve/curve_old.lean').read()
def rep(a, b, n=1):
    global t
    assert t.count(a) == n, (t.count(a), a); t = t.replace(a, b)
# roots
rep('end OldState', '''/-- the programs in a statement; definitions of propositions are opened -/
partial def behind (c : Name) : StateRefT (NameSet × Array Name) MetaM Unit := do
  if (← get).1.contains c || !(c.getRoot == `RangeLIS || c.getRoot == `DynLIS || c.getRoot == `WaveLIS) then return
  modify fun s => (s.1.insert c, s.2)
  let prop (t : Expr) : MetaM Bool := forallTelescopeReducing t fun _ r => return r.isProp
  match (← getEnv).find? c with
  | some (.thmInfo v) => for d in v.type.getUsedConstants do behind d
  | some (.defnInfo v) => if ← prop v.type then for d in v.value.getUsedConstants do behind d else modify fun s => (s.1, s.2.push c)
  | some (.inductInfo v) => if ← prop v.type then for k in v.ctors do if let some i := (← getEnv).find? k then for d in i.type.getUsedConstants do behind d
  | _ => return
/-- the theorem `s` of the file `m`, in any namespace -/
def theorems (m : Name) (s : String) : MetaM (Array Name) := do
  let env ← getEnv
  let some i := env.header.moduleNames.idxOf? m | throwError "no file {m}"
  let r := (env.header.moduleData[i]!).constNames.filter fun n => n.componentsRev.head! == .mkSimple s && ((env.find? n).any fun c => c matches .thmInfo _)
  if r.isEmpty then throwError "no theorem {s} in {m}"
  return r
def rootsOf (l : List (Name × String)) : MetaM (Array Name) := do
  let work : StateRefT (NameSet × Array Name) MetaM Unit := l.forM fun (m, x) => do for n in ← theorems m x do behind n
  let (_, s) ← work.run ({}, #[])
  return s.2
''' + 'def names : List (Name × String) := [' + ', '.join(f'(`{m}, "{x}")' for m, x in [('RangeLIS.PaperText.' + a.split('.')[0], a.split('.')[-1]) for l in open('Checks/Paper/paper1_labels.txt') if not l.startswith('#') and len(l.split()) == 4 for a in l.split()[3].split(',')] + HEAD) + ''']
elab "#old_paper" real:("real")? : command => liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) do
  let rs ← rootsOf names
  let (L, s) ← run rs.toList false real.isSome
  let env ← getEnv
  let mut has : Array Name := #[]
  for n in L do
    let vs := [n, n ++ `_f, n ++ `_unary, n ++ `_unary._f].filterMap fun m => (env.find? m).bind (·.value?)
    if vs.any fun v => (v.find? fun e => prims.any (fun q => e.isConstOf q.1) || (e.isAppOfArity ``HAppend.hAppend 6 && e.getAppArgs[0]!.isAppOf ``Array)).isSome then has := has.push n
  logInfo ("\\n".intercalate ((rs.toList.map toString).mergeSort.map ("ROOT " ++ ·)))
  logInfo ("\\n".intercalate ((L.toList.map toString).mergeSort.map ("READ " ++ ·)))
  logInfo ("\\n".intercalate ((has.toList.map toString).mergeSort.map ("WRITER " ++ ·)))
  logInfo s!"OLDSTATE {names.length} theorems, {rs.size} definitions in them, {L.size} read, {has.size} write, {s.msgs.size} complaints\\n{"\\n".intercalate (s.msgs.qsort (· < ·)).toList}"
end OldState''')
heads = 'import RangeLIS.PaperText.All\n' + ''.join(f'import {m}\n' for m in dict.fromkeys(m for m, _ in HEAD))
body = {'all': '#old_paper\n', 'real': '#old_paper real\n'}.get(mode) or open(mode).read()
open(out, 'w').write(heads + 'set_option linter.all false\n' + t + '\n' + body)
