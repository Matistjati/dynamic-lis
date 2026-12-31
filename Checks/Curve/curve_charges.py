"""Makes the checker for the programs of the full solution (RangeLIS/Curve) from Checks/Curve/Charges.lean.  Run in the root of the project:   python3 Checks/Curve/curve_charges.py checker OUT [TESTFILE]
The rules that differ from Charges.lean, and every accepted exception with its reason, are in Checks/Curve/curve_charges.md.  
Not seen: numbers that grow by sums in a loop, or by `2 * x` from one event to the next (products, powers, and doublings in a recursion are listed: NUMBER); an array that is written while the old one is kept (that is check_curve_old.sh); a function that comes out of a program that is an argument (only its use is listed); whether a reason is true.
If Charges.lean changes so that a text is not found exactly once, this stops."""
import sys, os, glob, re
CH = 'Checks/Curve/Charges.lean'
B = '.lake/build/lib/lean/'
def modules():
    """the modules of the full solution that are built; those that are not are printed and must be empty in the final run"""
    ms = sorted('RangeLIS.Curve.' + os.path.basename(f)[:-5] for f in glob.glob('RangeLIS/Curve/*.lean'))
    ms = [m for m in ms if m != 'RangeLIS.Curve.All']
    have = [m for m in ms if os.path.exists(B + m.replace('.', '/') + '.olean')]
    return have, [m for m in ms if m not in have]
def rep(t, a, b, n=1):
    assert t.count(a) == n, (t.count(a), a[:90]); return t.replace(a, b)
here = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(here, 'curve_accepted.py')).read())   # FREE, ACCEPTED, SPECS, UNPAID, GIVEN
t = open(CH).read()
end = '\nend Charges\n'
assert t.startswith('import RangeLIS\n') and t.count(end) == 1
have, miss = modules()
# argument 3: "GROUP/SHARD/SHARDS": the group of modules (curve_modules.py) and the part of the roots, so that the parts run side by side
grp, shard, shards = (int(x) for x in (sys.argv[3] if len(sys.argv) > 3 else '0/0/1').split('/'))
have = open('.lake/curve_groups').read().split('\n')[grp].split()
t = '\n'.join('import ' + m for m in have) + '\n' + t[len('import RangeLIS\n'):t.index(end)]
# 1. constant-time functions of the library
t = rep(t, '   -- weight-balanced trees: the stored size', '   ' + ' '.join('`%s,' % x for x in FREE) + '\n   -- weight-balanced trees: the stored size')
t = rep(t, '`PSigma, `Ordnode]', '`PSigma, `Ordnode, `Sum]')
t = rep(t, 'def accepted : List (Name × Name × List Name × String) :=\n  [', 'def accepted : List (Name × Name × List Name × String) :=\n  [' + ''.join('(`%s, `%s, [], "%s"),\n   ' % a for a in ACCEPTED))
# 2. not programs
t = rep(t, '/-! ### Part 1: types -/', '''/-- **Not programs**: used by statements only.  They are not read and are no roots; a program that calls one is a complaint (`calls a specification`). -/
def specs : List Name := [''' + ', '.join('`' + x for x in SPECS) + ''']
def specPrefix : List Name := [''' + ', '.join('`' + x for x in SPECPRE) + ''']
/-- types that only statements use: a definition with such an argument is no program -/
def specTypes : List Name := [''' + ', '.join('`' + x for x in SPECTYPES) + ''']
def isSpec (n : Name) : Bool := specs.contains n || specPrefix.any (·.isPrefixOf n)

/-- Is the list `e` written out, `[a, b, …]`? -/
partial def isWritten (e : Expr) : Bool := let e := e.consumeMData; e.isAppOfArity `List.nil 1 || e.isAppOfArity `List.cons 3 && isWritten e.appArg!

/-! ### Part 1: types -/''')
t = rep(t, '''/-! ### Part 1: one definition -/''', '''/-- Has `n` an argument of a type of `specTypes`? -/
def onlyStated (n : Name) : MetaM Bool := do
  let some i := (← getEnv).find? n | return false
  if (i matches .inductInfo _) || (i matches .ctorInfo _) || ((← getEnv).isProjectionFn n) then return false
  forallTelescope i.type fun xs _ => xs.anyM fun x => do return (constants (← inferType x)).toList.any specTypes.contains

/-! ### Part 1: one definition -/''')
t = rep(t, '''    if isProject env c then
      if (bodyOf env c).isNone''', '''    if isProject env c then
      if isSpec c || (← onlyStated c) then return ← fail s!"calls a specification, {c}"
      if (bodyOf env c).isNone''')
# 3. functions in types: say whether they are counted
t = rep(t, '''  if t.isForall then return some "a function"
''', '''  if t.isForall then return some (← forallTelescopeReducing t fun _ b => do
    if (counters.any fun c => (b.consumeMData.getAppFn).isConstOf c) then return "a COUNTED function"
    return "a PLAIN function")
''')
# 4. A function in a FIELD of a record of the project is allowed here, in a state and in an argument, and printed in the list FIELDS: its body is read where the record is made.
#    `look`: the old rule, to say which recursions carry such records (list CARRIES: a function that is wrapped once more in every call is hidden work).  Classes of default values are free.
t = rep(t, '''  | free | hidden | strict
''', '''  | free | hidden | strict | look
''')
t = rep(t, '''        if keeps && (← isReader tx) then continue
''', '''        if keeps && (← isReader tx) then continue
        if vars == .free || vars == .hidden then
          if tx.isAppOf `Inhabited then continue
          if !(← isProp tx) && !(← typeFormer tx) && (← whnf tx).isForall then continue
''')
t = rep(t, '''      for x in xs do if let some why ← notArg (← inferType x) (depth + 1) then return some why
      return none
    if why.isSome then return why
  return none
''', '''      for x in xs do
        let tx ← inferType x
        if tx.isAppOf `Inhabited then continue
        if isProject env c && !(← isProp tx) && !(← typeFormer tx) && (← withTransparency .all (whnf tx)).isForall then continue
        if let some why ← notArg tx (depth + 1) then return some why
      return none
    if why.isSome then return why
  return none
''')
t = rep(t, '''            if let some why ← dataWhy (← inferType x) .free (← read).memo then fail s!"the recursion carries {why}"
''', '''            if let some why ← dataWhy (← inferType x) .free (← read).memo then fail s!"the recursion carries {why}"
            else if let some why ← dataWhy (← inferType x) .look (← read).memo then unless why == "a type that is an argument" do fail s!"CARRIES {why}"
''')
t = rep(t, '''          if let some k ← isClass? t then fail s!"takes an instance of {k}"
''', '''          if t.isAppOf `Inhabited then continue
          if let some k ← isClass? t then fail s!"takes an instance of {k}"
''')
t = rep(t, '''          else if let some why ← notArg t then fail s!"takes {why}"''', '''          else if let some why ← notArg t then fail s!"takes {why}: {← x.fvarId!.getUserName} : {(toString (← ppExpr t)).replace "\\\\n" " "}"''')
# 4a. a function that is put into a record and contains another stored function: list WRAPS, with the field and with all that it holds on to.
#     GROWS: it is made from a value that can itself hold such a record, and is no copy: this is how a function gets one layer thicker at each event.
#     PAIRS: the same for a function in a pair, an option or a list.  Every line of these lists must be in the list of read lines (curve_read.txt), with a reason.
t = rep(t, """/-- A constructor, field or case split of the type `s` is free: a type of the list or of the project, a class, a proposition. -/
""", """/-- What a function holds on to and is not plain data: variables, and what is read out of them.  A `let` is replaced by its value. -/
partial def holdsOn (e : Expr) (mine : Array Expr) : Walk (Array Expr) := do
  let e := e.consumeMData
  let t ← inferType e
  if (← isProp t) || (← typeFormer t) then return #[]
  match e with
  | .lam n t b bi => withLocalDecl n bi t fun x => holdsOn (b.instantiate1 x) (mine.push x)
  | .letE _ _ v b _ => holdsOn (b.instantiate1 v) mine
  | _ =>
    if let some x ← readOut? e then
      if mine.contains x then return #[]
      if (← dataWhy t .strict (← read).memo).isNone then return #[]
      if let some v ← x.fvarId!.getValue? then
        return ← holdsOn (← whnfCore (e.replaceFVar x v)) mine
      return #[e]
    let mut r := #[]
    for a in e.getAppArgs do for y in ← holdsOn a mine do unless r.contains y do r := r.push y
    match e.getAppFn.consumeMData with
    | .const .. | .lit _ => return r
    | .proj _ _ b => return r ++ (← holdsOn b mine)
    | f => if f == e then return r else return r ++ (← holdsOn f mine)

/-- Can a value of type `t` hold a record of the type `s`, or (`none`) a function? -/
partial def canHold (s : Option Name) (t : Expr) (seen : IO.Ref (Std.HashSet Expr)) : MetaM Bool := withTransparency .all do
  if (← isProp t) || (← typeFormer t) then return false
  let t := (← whnf t).consumeMData
  if t.isSort then return false
  if t.isForall then
    if s.isNone then return true
    return ← forallTelescopeReducing t fun _ b => canHold s b seen
  let .const c us := t.getAppFn | return false
  if some c == s then return true
  let some (.inductInfo i) := (← getEnv).find? c | return false
  let key := mkAppN t.getAppFn (t.getAppArgs.extract 0 i.numParams)
  if (← seen.get).contains key then return false
  seen.modify (·.insert key)
  for k in i.ctors do
    let kt ← inferType (mkAppN (.const k us) (t.getAppArgs.extract 0 i.numParams))
    if ← forallTelescopeReducing kt fun xs _ => xs.anyM fun x => do canHold s (← inferType x) seen then return true
  return false

/-- Is `a` read out of a variable, without anything around it?  Then no layer is added. -/
partial def isCopy (a : Expr) : Walk Bool := do
  let some x ← readOut? a.eta | return false
  if let some v ← x.fvarId!.getValue? then return ← isCopy (← whnfCore (a.eta.replaceFVar x v))
  return true

/-- The function `a` goes into the field `f` of the record `c`. -/
partial def keptFunction (c : Name) (f : String) (a : Expr) (own : Option Name) : Walk Unit := do
  let hs ← holdsOn a #[]
  let mut l := #[]; let mut g := #[]
  let copied ← isCopy a
  let mut plain := true
  for h in hs do
    if let some why ← dataWhy (← inferType h) .strict (← read).memo then unless why == "a type that is an argument" do plain := false
    let s := (toString (← ppExpr h)).replace "\\n" " "
    unless l.contains s do l := l.push s
    if let some x ← readOut? h then
      unless copied do if ← canHold own (← inferType x) (← IO.mkRef {}) then unless g.contains s do g := g.push s
  if own.isSome then
    unless plain do fail s!"{if copied then "COPIES" else "WRAPS"} in {c}.{f}: {", ".intercalate (l.qsort (· < ·)).toList}"
    unless g.isEmpty do fail s!"GROWS in {c}.{f}: made from {", ".intercalate (g.qsort (· < ·)).toList}"
  else unless g.isEmpty do fail s!"PAIRS in {c}: made from {", ".intercalate (g.qsort (· < ·)).toList}"

/-- Is `e` a number that is written out? -/
partial def numeral (e : Expr) : Bool := let e := e.consumeMData
  e.isRawNatLit || e.isAppOf `OfNat.ofNat || ((e.isAppOf `Nat.cast || e.isAppOf `Neg.neg || e.isAppOf `IntCast.intCast || e.isAppOf `NatCast.natCast) && numeral e.appArg!)

/-- Has the definition a recursion as its body? -/
partial def loops (n : Name) : MetaM Bool := do
  let env ← getEnv
  let some v := bodyOf env n | return false
  if v.getUsedConstants.any isRecursor then return true
  match n with
  | .str p s => if isPartName s then loops p else return false
  | _ => return false

/-- Products: a number that is multiplied by itself, or by another one, in every round soon has more than `O(log n)` bits.  A product with a written number, and `x + x`, only where the definition is a recursion or a record is made. -/
partial def product (c : Name) (as : Array Expr) : Walk Unit := do
  if as.size < 2 then return
  let x := as[as.size - 2]!.consumeMData; let y := as[as.size - 1]!.consumeMData
  let isMul := [`HMul.hMul, `Mul.mul, `Nat.mul, `Int.mul].contains c
  let isAdd := [`HAdd.hAdd, `Add.add, `Nat.add, `Int.add].contains c
  let isShift := [`HShiftLeft.hShiftLeft, `Nat.shiftLeft, `HPow.hPow, `Nat.pow].contains c
  unless isMul || isAdd || isShift do return
  if numeral x && numeral y then return
  let one := numeral x || numeral y
  let what := if isMul && !one then some (if x == y then "SQUARE" else "PRODUCT") else if isShift then some "POWER"
    else if (isMul && one) || (isAdd && x == y) then some "DOUBLE" else none
  let some what := what | return
  if what == "DOUBLE" && !(← loops (← read).me) then return
  let s := fun (e : Expr) => do return (toString (← ppExpr e)).replace "\\n" " "
  fail s!"NUMBER {what} {← s x} , {← s y}"

/-- A constructor, field or case split of the type `s` is free: a type of the list or of the project, a class, a proposition. -/
""")
t = rep(t, """  let some i := env.find? c | return
  match i with
  | .thmInfo _""", """  product c as
  let some i := env.find? c | return
  match i with
  | .thmInfo _""")
t = rep(t, """    if keepers.any (·.1 == k.induct) then stores k.induct k.numParams as e
""", """    if keepers.any (·.1 == k.induct) then stores k.induct k.numParams as e
    for h : j in [k.numParams:as.size] do
      let a := as[j]
      let ta ← inferType a
      if !(← isProp ta) && !(← typeFormer ta) && (← withTransparency .all (whnf ta)).isForall then
        let f := ((if isStructure env k.induct then getStructureFields env k.induct else #[])[j - k.numParams]?.map toString).getD (toString (j - k.numParams))
        keptFunction c f a (if isProject env k.induct then some k.induct else none)
""")
# 4b. the call graph, for the question which final program runs a definition
t = rep(t, '''      (← read).next.modify (·.push c)
''', '''      (← read).next.modify (·.push c)
      (← read).edges.modify (·.insert (owner env me, owner env c))
''')
t = rep(t, '''  next : IO.Ref (Array Name)
''', '''  next : IO.Ref (Array Name)
  edges : IO.Ref (Std.HashSet (Name × Name))
''')
t = rep(t, '''  let mut todo := todo
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!''', '''  let edges ← IO.mkRef {}
  let mut todo := todo
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!''')
t = rep(t, "memo, report, clean, next, given := ← IO.mkRef #[] }", "memo, report, clean, next, edges, given := ← IO.mkRef #[] }")
t = rep(t, "clean := ← IO.mkRef {}, next, given := ← IO.mkRef #[] }", "clean := ← IO.mkRef {}, next, edges := ← IO.mkRef {}, given := ← IO.mkRef #[] }")
t = rep(t, "  return (← report.get, seen)\n", '''  IO.FS.writeFile (".lake/curve.edges." ++ (← IO.Process.getPID).toUInt64.toNat.repr) ("\\n".intercalate ((← edges.get).toList.map fun (a, b) => s!"{a} {b}"))
  return (← report.get, seen)
''')
# 5. as for the paper: predicates in a record, an array that is written out, `if` in front of the ticks
t = rep(t, '''      if ← typeFormer (← inferType a) then unless ← isProp a do
''', '''      if ← typeFormer (← inferType a) then unless (← isProp a) || (← forallTelescopeReducing (← inferType a) fun _ b => return b.isProp) do
''')
t = rep(t, '''  let some i := env.find? c | return
  match i with
  | .thmInfo _''', '''  let some i := env.find? c | return
  if c == `List.toArray && as.size == 2 && isWritten as[1]! then return
  match i with
  | .thmInfo _''')
t = rep(t, '''    if c == `PUnit.unit then return true
    let as := e.getAppArgs
''', '''    if c == `PUnit.unit then return true
    let as := e.getAppArgs
    if (c == `ite || c == `dite) && as.size == 5 then return (← ticksFirst as[3]!) && (← ticksFirst as[4]!)
''')
# 6. roots, and what is printed
t = rep(t, '''    if m.getRoot == `RangeLIS && !modelFiles.contains m then
      for n in d.constNames do if ← isRoot ops n then roots := roots.push n
''', '''    if (`RangeLIS.Curve).isPrefixOf m && (GRP == 0 || [HAVE].contains m) then
      unless m.toString.hash.toNat %% %d == %d do continue
      for n in d.constNames do unless isSpec n || (← onlyStated n) do if ← isRoot ops n then roots := roots.push n
'''.replace('GRP', str(grp)).replace('HAVE', ', '.join('`' + m for m in have) if grp else '') % (shards, shard))
# names of the library that the full solution does not import; a new one in FREE or ACCEPTED that is not there stops the run
t = rep(t, '  for n in all do unless env.contains n do throwError "no declaration {n}"', '  for n in [' + ', '.join('`' + x for x in FREE + [y for a in ACCEPTED for y in a[:2]] + SPECS) + '] do unless env.contains n do logInfo s!"ABSENT {n}"\n  discard <| pure all')
stop = '  unless r.bad.isEmpty do throwError "not charged:\\n{"\\n".intercalate r.bad.toList}"\n'
t = rep(t, stop, '''  let line := fun (a : Array String) => "\\n".intercalate (a.qsort (· < ·)).toList
  let where_ := fun (n : Name) => s!"{(moduleOf env n).getString!} {n}"
  let inC := fun (n : Name) => (`RangeLIS.Curve).isPrefixOf (moduleOf env n)
  let mine := (roots.foldl (fun s x => s.insert (owner env x)) ({} : NameSet)).toList.toArray.map where_
  -- every function in a field of a type of the full solution
  let mut fields := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`RangeLIS.Curve).isPrefixOf m then
      for n in d.constNames do
        if let some (.inductInfo i) := env.find? n then
          if ← forallTelescopeReducing i.type fun _ b => return b.isProp then continue
          for k in i.ctors do
            let some kc := env.find? k | continue
            let l ← forallTelescopeReducing kc.type fun xs _ => do
              let mut l := #[]
              for x in xs.extract i.numParams xs.size do
                let tx ← inferType x
                if (← isProp tx) || (← typeFormer tx) then continue
                if (← withTransparency .all (whnf tx)).isForall then
                  let kind := if ← isReader tx then "COUNTED" else "PLAIN"
                  l := l.push ((s!"{kind} {m.getString!} {k.getPrefix}.{← x.fvarId!.getUserName} : {← ppExpr tx}").replace "\\n" " ")
              return l
            fields := fields ++ l
  logInfo s!"PROGRAMS {mine.size}\\n{line mine}\\nHELPERS\\n{line ((r.helpers.toList.filter inC).toArray.map where_)}\\nFIELDS\\n{line fields}\\nLATER\\n{line (r.later.toList.toArray.map fun n => s!"defer: {n}")}\\n{line (r.goesOn.toList.toArray.map fun n => s!"work: {n}")}\\nCOMPLAINTS {r.bad.size}\\n{line r.bad}\\nEND"
  if true then return
''')
# the module of the definition in every complaint
t = rep(t, '''  let s := s!"{shown (owner (← getEnv) c.me)}: {why}"''', '''  let s := s!"{(moduleOf (← getEnv) c.me).getString!} {shown (owner (← getEnv) c.me)}: {why}"''')
# all complaints about the planted programs in the form of the main output: merge.py --planted must call them NEW
LINES = '''
elab "#lines" xs:ident* : command => liftTermElabM do
  let mut all := #[]
  for x in xs do all := (all.push s!"PLANTED {x.getId}") ++ (← checkAll [x.getId]).1.bad
  logInfo s!"COMPLAINTS {all.size}\\n{"\\n".intercalate all.toList}\\nEND"
'''.replace('\\\\n', '\\n')
test = open(sys.argv[4]).read() if len(sys.argv) > 4 else ''
open(sys.argv[2], 'w').write(t + LINES + end + '\nset_option linter.unusedVariables false\nset_option maxHeartbeats 0\n#charges\n' + test)
print(len(have), 'modules; not built:', *miss)
