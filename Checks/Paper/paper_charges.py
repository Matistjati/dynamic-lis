"""Makes the checker for the paper's programs from Checks/Curve/Charges.lean. Run in the root of the project:   python3 Checks/Paper/paper_charges.py checker OUT   |   python3 Checks/Paper/paper_charges.py computes PROGRAMS OUT   |   python3 Checks/Paper/paper_charges.py read RAW

checker: the checker of the library with the rules of Checks/Paper/paper_charges.md, section 4, and the self-test at the end. If Charges.lean changes so that a text is not found exactly once, this stops.
computes: Checks/Paper/PaperComputes.lean with one command for all programs that the checker has listed: it finds a program that computes a price or a specification, which the checker does not open.
read: takes the section READ (products, powers and doublings of numbers; what is put into the stream of random bits) out of the output of the checker, prints the rest, and fails if a line is not in Checks/Paper/paper_read.txt."""
import re, sys
CH = 'Checks/Curve/Charges.lean'
SPECS = '''Cube.scoreCost Cube.unitCost Cube.dictCost Cube.planPrice Cube.rowPrice Cube.winPrice Cube.buildPrice Cube.lgY LL Legs.gridOf Legs.static B.cells B.shift Cube.idealScores
Cube.Static.buildT Cube.Whole.unitCost Cube.Whole.cubeJobPrice Cube.partsT_k Cube.partsT_e Cube.Filled.unitCost Cube.Filled.cubeJobPrice Below.leafSetT
Cube.Layer.bindI Cube.Layer.layerI Cube.Layer.stagesI Cube.Layer.restI Cube.Layer.buildI
Below.Trade.leafSetQ Below.Trade.oneSet Cube.Gap.pushI Cube.GrowList.rows Cube.GrowList.wordsOf Cube.GrowList.spO'''.split()
# numbers that a program may read: the budget of a round, the sizes `n, U, S, Y` of thm:cube, the number of cells of a list.  PaperComputes.lean says who reads them, and that they depend on the parameters only
BUDGET = ['RangeLIS.PaperText.' + x for x in ('Cube.cubeBudget', 'Cube.Filled.cubeBudget', 'Cube.cubePar')] + ['RangeLIS.Gap.slotN', 'RangeLIS.PaperText.Sweep.sizeW']
ACCOUNTS = 'DynLIS.CubeOuter.lg RangeLIS.Corridor.Wrap.book RangeLIS.Corridor.Wrap.booked RangeLIS.Corridor.Worst.memory RangeLIS.Corridor.Worst.run RangeLIS.Corridor.Worst.served RangeLIS.Corridor.Worst.stepsOf'.split()
FILL = """
/-! **Programs that are written for any parts.** `Cube.Whole.X` has a parameter `P : Parts`, the programs for the scores. The theorems of the text are about `Whole.X partsT`. A program that is a variable cannot be read, so `#fill X` makes
`Cube.Filled.X`: the body of `Whole.X` with `partsT` for `P`, `scoresT` for `P.scores`, `scoreBuildT` for `P.build`, and `Filled.Y` for each `Whole.Y partsT`. The kernel checks that it is `Whole.X partsT`, by `rfl`.
`Cube.Filled.Gap.X` is made from `Cube.Gap.X` in the same way (arrays with empty positions, and lists), and `X._f`, the body of a recursion, together with `X`. -/
elab "#fill " xs:ident* : command => liftTermElabM do
  let W := `RangeLIS.PaperText.Cube.Whole; let F := `RangeLIS.PaperText.Cube.Filled; let G := `RangeLIS.PaperText.Cube
  let parts := mkConst `RangeLIS.PaperText.Cube.partsT
  let some (.defnInfo p) := (← getEnv).find? parts.constName! | throwError "no partsT"
  let env ← getEnv
  -- the source, the new name, and the place of `P` among the arguments
  let mut todo : Array (Name × Name × Nat) := #[]
  for x in xs do
    let n := if env.contains (W ++ x.getId) then W ++ x.getId else if env.contains (G ++ x.getId) then G ++ x.getId else `RangeLIS.PaperText ++ x.getId
    for (m, y) in [(n.str "_f", (F ++ x.getId).str "_f"), (n, F ++ x.getId)] do
      if let some c := env.find? m then
        let i ← forallTelescope c.type fun ys _ => do return (← ys.mapM (inferType ·)).findIdx? (·.isConstOf (W ++ `Parts))
        let some i := i | throwError "{m} has no parts"
        todo := todo.push (m, y, i)
    unless env.contains n do throwError "no definition {n}"
  let fill := fun (e : Expr) => Core.transform e (post := fun e => do
    let some c := e.getAppFn.constName? | return .done e
    let as := e.getAppArgs
    if let some i := env.getProjectionFnInfo? c then
      if as.size > 0 && as[0]! == parts then return .done ((mkAppN p.value.getAppArgs[i.numParams + i.i]! (as.extract 1 as.size)).headBeta)
    if let some (_, y, i) := todo.find? (·.1 == c) then
      if i < as.size && as[i]! == parts then return .done (mkAppN (mkConst y) (as.extract 0 i ++ as.extract (i + 1) as.size))
    return .done e)
  for (n, y, i) in todo do
    let some (.defnInfo d) := env.find? n | throwError "no definition {n}"
    forallBoundedTelescope d.type i fun ys _ => do
      let type ← mkForallFVars ys (← fill (← instantiateForall d.type (ys.push parts)))
      let value ← mkLambdaFVars ys (← fill (d.value.beta (ys.push parts)))
      let isProofOf := fun (e : Expr) => e.getAppFn.constName?.any fun c => (env.find? c).any (· matches .thmInfo _)
      if ((value.replace fun e => if isProofOf e then some (mkConst `True) else none).find? fun e => e.isConstOf parts.constName!).isSome then throwError "{n}: partsT is still there"
      addDecl (.defnDecl { d with name := y, type, value, all := [y] })
      let l := mkAppN (mkConst y) ys
      let same ← mkForallFVars ys (← mkEq l (mkAppN (mkConst n) (ys.push parts)))
      addDecl (.thmDecl { name := y ++ `same, levelParams := [], type := same, value := ← mkLambdaFVars ys (← mkEqRefl l) })
#fill unitCost cubeScores cubeDict CubeState CubeStateW cubeBuilder cubePre cubeRun cubeJobPrice cubeBudget cubeRowBuilder cubePreW cubeAssignW cubeRunW
  cubeAssign Gap.preW Gap.assignW Gap.runW Gap.pre Gap.assign Gap.run Gap.opW Gap.opsW Gap.ops GapList.preW Sweep.Whole.preR
"""
FILLED = ['cubePre', 'cubeRun', 'cubePreW', 'cubeAssignW', 'cubeRunW', 'cubeScores', 'cubeDict', 'cubeBuilder', 'cubeRowBuilder',
  'cubeAssign', 'Gap.preW', 'Gap.assignW', 'Gap.runW', 'Gap.pre', 'Gap.assign', 'Gap.run', 'Gap.opW', 'Gap.opsW', 'Gap.ops', 'GapList.preW', 'Sweep.Whole.preR']   # the programs among them
if sys.argv[1] == 'computes':
    out = open(sys.argv[2]).read()
    progs = re.search(r'^PROGRAMS \d+\n(.*?)\nHELPERS', out, re.S | re.M)[1].split('\n')
    # definitions that are not computed programs: records, projections and what the compiler makes; each of them is named here
    specs = ' '.join(['RangeLIS.PaperText.' + x for x in SPECS] + ACCOUNTS)
    budget = ' '.join(BUDGET)
    final = 'RangeLIS.PaperText.Cube.cubePre RangeLIS.PaperText.Cube.cubeRun RangeLIS.PaperText.Below.textS RangeLIS.PaperText.Cube.cubePreW RangeLIS.PaperText.Below.All.textT RangeLIS.PaperText.Cube.Filled.cubePre RangeLIS.PaperText.Cube.Filled.cubeRun RangeLIS.PaperText.Cube.Filled.cubePreW'
    final += ''.join(' RangeLIS.PaperText.' + x for x in ('Below.Trade.tradeText', 'XGap.listTrade', 'XGap.listWorst', 'XGap.listLine', 'XGap.growTrade', 'XGap.growWorst', 'XGap.bitsT', 'Cube.GapList.layS', 'Cube.GapList.editS', 'Sweep.parS', 'Sweep.startW', 'Sweep.arrW', 'Sweep.editT', 'Sweep.rangeW', 'Sweep.sweepV', 'Sweep.Whole.editR'))
    finalW = 'RangeLIS.PaperText.Cube.cubeAssignW RangeLIS.PaperText.Cube.cubeRunW RangeLIS.PaperText.Cube.Filled.cubeAssignW RangeLIS.PaperText.Cube.Filled.cubeRunW'   # they read the budget of a round, and nothing else
    finalG = ' '.join('RangeLIS.PaperText.Cube.Filled.' + x for x in ('Gap.preW', 'Gap.assignW', 'Gap.runW', 'Gap.pre', 'Gap.assign', 'Gap.run', 'Gap.opW', 'Gap.opsW', 'Gap.ops', 'GapList.preW', 'Sweep.Whole.preR'))   # the sizes, too
    # the programs that compute their numbers themselves (Uniform*.lean): none of the given numbers, and in thm:space only `rows`, the random bits as an array, which `readBits` pays
    finalU = [' '.join('RangeLIS.PaperText.Cube.Uniform.' + x for x in l.split()) for l in ('preU preA assignU assignA runU runA startU startAt stepU famU needT slotT spaceN spaceNL stepK spaceK', 'startK spaceFamU')] + [' '.join('RangeLIS.PaperText.' + x for x in ('B.lineT', 'B.worstPer', 'XGap.listPer', 'XGap.growPer'))] + [' '.join('RangeLIS.PaperText.' + x for x in ('Sweep.Uniform.startR', 'Sweep.Uniform.layAt', 'Sweep.Uniform.stepR', 'Sweep.sizeT', 'spaceT', 'Sweep.editT', 'Sweep.onceS'))]
    finalU = finalU if 'RangeLIS.PaperText.Cube.Uniform.preU' in progs else []
    t = open('Checks/Paper/PaperComputes.lean').read()
    assert all(p in progs for p in ' '.join([final, finalW, finalG] + finalU).split()), 'a final program was not read by the checker'
    open(sys.argv[3], 'w').write(t + FILL + f'\n#computes {final} : {specs} reading {budget}\n#computes {finalW} : {specs} reading {budget}\n#computes {finalG} : {specs} reading {budget}\n{"".join(f"#computes {l} : {specs} DynLIS.CubeOuter.O6.fuelOf DynLIS.Headline.ranks reading {budget}" + chr(10) for l in finalU)}#computes {" ".join(progs)} : {specs} reading {budget}\n')
    sys.exit()
if sys.argv[1] == 'read':
    one = lambda x: re.sub(r'\s+', ' ', x).strip()
    codes, known = set(), {}
    for l in open('Checks/Paper/paper_read.txt'):
        if m := re.match(r'#  (\w+) = \S', l): codes.add(m[1])
        if l[0] == '#' or not l.strip(): continue
        c, d, k, x = l.rstrip('\n').split(' | ', 3)
        if c not in codes: sys.exit(f'paper_read.txt: no reason {c}')
        for y in x.split(' ;; '): known[one(f'{d}: {k} {y}')] = c
    t = open(sys.argv[2]).read()
    if t.count('\nREAD\n') != 1 or t.count('\nCOMPLAINTS ') != 1: sys.exit('the output has no section READ')
    a, b = t.index('\nREAD\n'), t.index('\nCOMPLAINTS ')
    now = {one(l) for l in re.sub(r'\n +', ' ', t[a + 6:b]).split('\n') if l.strip()}
    if not now: sys.exit('the section READ is empty')
    new = sorted(now - set(known))
    for l in new: print('NEW ' + l, file=sys.stderr)
    if gone := set(known) - now: print(f'{len(gone)} lines of paper_read.txt are not used, first: {min(gone)}', file=sys.stderr)
    sys.stdout.write(t[:a] + t[b:])
    sys.exit(1 if new else 0)
assert sys.argv[1] == 'checker'
def rep(t,a,b,n=1):
    assert t.count(a)==n,(t.count(a),a[:80]); return t.replace(a,b)
t=open(CH).read()
end='\nend Charges\n'
assert t.startswith('import RangeLIS\n') and t.count(end)==1
t='import RangeLIS.PaperText.All\n'+t[:t.index(end)]
# 1. constants
t=rep(t,'   -- weight-balanced trees: the stored size','''   -- the paper: default of an array that is read, one case of an option, comparisons of numbers, pairs and options of numbers
   `instInhabitedNat, `instInhabitedOption, `instInhabitedProd, `Option.bind, `Option.elim, `Bool.or, `bne, `instBEqOfDecidableEq,
   `instDecidableEqFin,
   -- weight-balanced trees: the stored size''')
t=rep(t,'`PSigma, `Ordnode]','`PSigma, `Ordnode, `Sum]')
# 2. accepted in one definition
t=rep(t,'def accepted : List (Name × Name × List Name × String) :=\n  [','''def accepted : List (Name × Name × List Name × String) :=
  [(`RangeLIS.PaperText.Cube.Par.M, `instHPow, [], "`S ^ 2`: the exponent is the number 2"),
   (`RangeLIS.PaperText.Cube.Par.M, `NPow.toPow, [], "the same"),
   (`RangeLIS.PaperText.Cube.Par.M, `Nat.instMonoid, [], "the same"),
   (`RangeLIS.PaperText.Cube.bits, `Nat.clog, [`RangeLIS.PaperText.Cube.cubePre, `RangeLIS.PaperText.Cube.cubePreW, `RangeLIS.PaperText.Cube.Filled.cubePre, `RangeLIS.PaperText.Cube.Filled.cubePreW, `RangeLIS.PaperText.Cube.Coins.bit], "one parameter, made once in preprocessing; the theorem names it as given"),
   (`RangeLIS.PaperText.Cube.drawS, `List.range, [], "the list 0, ..., Q-1, given to a pass that pays for each element"),
   (`RangeLIS.PaperText.Cube.numsL, `List.finRange, [], "the same"),
   (`RangeLIS.PaperText.Cube.textRun, `List.instAppend, [], "the list of the reports for the adversary: the theorem names it as not counted"),
   (`RangeLIS.PaperText.Cube.textRun, `instHAppendOfAppend, [], "the same"),
   (`RangeLIS.PaperText.Cube.cubeBuilder, `Nat.instLinearOrder, [], "the larger of two prices, in a type"),
   (`RangeLIS.PaperText.Cube.cubeRowBuilder, `Nat.instLinearOrder, [], "the same"),
   (`RangeLIS.PaperText.Cube.Filled.cubeBuilder, `Nat.instLinearOrder, [], "the same"),
   (`RangeLIS.PaperText.Cube.Filled.cubeRowBuilder, `Nat.instLinearOrder, [], "the same"),
   (`RangeLIS.PaperText.Cube.Filled.cubeBuilder, `instHPow, [], "a price `k (lg (M+Y))^e`, in a type"),
   (`RangeLIS.PaperText.Cube.Filled.cubeBuilder, `NPow.toPow, [], "a price `k (lg (M+Y))^e`, in a type"),
   (`RangeLIS.PaperText.Cube.Filled.cubeBuilder, `Nat.instMonoid, [], "a price `k (lg (M+Y))^e`, in a type"),
   (`RangeLIS.PaperText.Cube.Filled.cubeRowBuilder, `instHPow, [], "a price `k (lg (M+Y))^e`, in a type"),
   (`RangeLIS.PaperText.Cube.Filled.cubeRowBuilder, `NPow.toPow, [], "a price `k (lg (M+Y))^e`, in a type"),
   (`RangeLIS.PaperText.Cube.Filled.cubeRowBuilder, `Nat.instMonoid, [], "a price `k (lg (M+Y))^e`, in a type"),
   (`RangeLIS.PaperText.Cube.rowH, `Nat.log, [`RangeLIS.PaperText.Cube.orderL], "one parameter, the height of the tree of the cells, read in preprocessing; the theorem names it as given"),
   (`RangeLIS.PaperText.Cube.orderL, `instHPow, [], "`2 ^ rowH c`, one parameter; the theorem names it as given"),
   (`RangeLIS.PaperText.Cube.orderL, `NPow.toPow, [], "the same"),
   (`RangeLIS.PaperText.Cube.orderL, `Nat.instMonoid, [], "the same"),
   (`RangeLIS.PaperText.Cube.runW, `List.instAppend, [], "the list of the reports for the adversary: the theorem names it as not counted"),
   (`RangeLIS.PaperText.Cube.runW, `instHAppendOfAppend, [], "the same"),
   (`RangeLIS.PaperText.Cube.Filled.Gap.runW, `List.instAppend, [], "the same"),
   (`RangeLIS.PaperText.Cube.Filled.Gap.runW, `instHAppendOfAppend, [], "the same"),
   (`RangeLIS.PaperText.Cube.Filled.Gap.run, `List.instAppend, [], "the same"),
   (`RangeLIS.PaperText.Cube.Filled.Gap.run, `instHAppendOfAppend, [], "the same"),
   (`RangeLIS.PaperText.Cube.Gap.runL, `List.instAppend, [], "the same"),
   (`RangeLIS.PaperText.Cube.Gap.runL, `instHAppendOfAppend, [], "the same"),
   (`RangeLIS.PaperText.Cube.Gap.runO, `List.instAppend, [], "the same"),
   (`RangeLIS.PaperText.Cube.Gap.runO, `instHAppendOfAppend, [], "the same"),
   (`RangeLIS.PaperText.Cube.GapList.runS, `List.instAppend, [], "the same"),
   (`RangeLIS.PaperText.Cube.GapList.runS, `instHAppendOfAppend, [], "the same"),
   (`RangeLIS.PaperText.Cube.GapSpace.runE, `List.instAppend, [], "the same"),
   (`RangeLIS.PaperText.Sweep.Whole.runR, `List.instAppend, [], "the same"),
   (`RangeLIS.PaperText.Sweep.Whole.runR, `instHAppendOfAppend, [], "the same"),
   (`RangeLIS.PaperText.Sweep.sub, `Option.toList, [], "`o.toList ++ b`: no cell or one cell in front of a list"),
   (`RangeLIS.PaperText.Sweep.sub, `List.instAppend, [], "the same"),
   (`RangeLIS.PaperText.Sweep.sub, `instHAppendOfAppend, [], "the same"),
   (`RangeLIS.PaperText.Cube.GapSpace.runE, `instHAppendOfAppend, [], "the same"),
   (`RangeLIS.PaperText.Cube.GrowList.runG, `List.instAppend, [], "the same"),
   (`RangeLIS.PaperText.Cube.GrowList.runG, `instHAppendOfAppend, [], "the same"),
   (`RangeLIS.PaperText.Below.Trade.oneDays, `List.instGetElem?NatLtLength, [`RangeLIS.PaperText.Below.Trade.oneDays], "the loop over the given events in a statement: the next event"),
   (`RangeLIS.PaperText.Below.Trade.leafDays, `List.instGetElem?NatLtLength, [`RangeLIS.PaperText.Below.Trade.leafDays], "the same"),
   (`RangeLIS.PaperText.Below.seenT, `instDecidableEqProd, [], "one comparison of two pairs of numbers"),
   (`RangeLIS.PaperText.Below.walkT, `instDecidableEqProd, [], "the same"),
   (`RangeLIS.PaperText.Cube.Gap.pushS, `Array.push, [], "the next cell of an array whose last size, `n + 2`, is known before; one step for each"),
   ''')
t=rep(t,'[(`RangeLIS.Corridor.Alg.ops, [`RangeLIS.Corridor.Alg.rootPair],','[(`RangeLIS.Corridor.Alg.ops, [`RangeLIS.Corridor.Alg.rootPair, `RangeLIS.PaperText.B.lvlAt],')
# 2a. the trees of lem:sweeps: `T 0` is a list of integers, `T (i+1)` a record with a list of `T i`. The checker looks at both and goes on by induction, as for `Alg.Body`; a function in one of them is refused
t=rep(t,'/-- **Types that recurse**','''/-! A planted tree by recursion on the height, as `Sweep.T`, that keeps a function in each node. To stand on the list `families` does not help it (`Mut.keepF`, below). -/
structure _root_.Mut.FNode (β : Type) where
  c : Nat
  f : Nat → Nat
  sl : List β
def _root_.Mut.TF : Nat → Type
  | 0 => List Int
  | i+1 => Mut.FNode (Mut.TF i)

/-- **Types that recurse**''')
t=rep(t,'''def families : List (Name × String) :=
  [''','''def families : List (Name × String) :=
  [(`RangeLIS.PaperText.Sweep.T, "the trees of height `i` of lem:sweeps"), (`Mut.TF, "a planted tree with a function in each node: it must be refused although it is on this list"),
   ''')
# 3. never opened, never a root
t=rep(t,'/-! ### Part 1: types -/','''/-- **Not programs**: prices, accounts, forms of the input, and a witness. They are not read and are no roots. -/
def specs : List (Name × String) :=
  ([`Cube.scoreCost, `Cube.unitCost, `Cube.dictCost, `Cube.planPrice, `Cube.rowPrice, `Cube.winPrice, `Cube.buildPrice, `Cube.lgY, `LL].map fun n => (`RangeLIS.PaperText ++ n, "price")) ++
  [(`DynLIS.CubeOuter.lg, "price")] ++
  ([`Wrap.book, `Wrap.booked, `Worst.memory, `Worst.run, `Worst.served, `Worst.stepsOf].map fun n => (`RangeLIS.Corridor ++ n, "account: the field `space`")) ++
  ([`B.cells, `B.shift, `Legs.gridOf, `Legs.static].map fun n => (`RangeLIS.PaperText ++ n, "form of the input")) ++
  [(`RangeLIS.PaperText.Cube.idealScores, "witness that the contract can hold")] ++
  [(`RangeLIS.PaperText.Cube.cubeBudget, "the budget of a round: a number that the program reads and does not compute; the theorem names it as given"),
   (`RangeLIS.PaperText.Cube.Filled.cubeBudget, "the same, for the program of the text"), (`RangeLIS.PaperText.Cube.Static.buildT, "form of the input"),
   (`RangeLIS.PaperText.Below.leafSetT, "a setting for the proofs"), (`RangeLIS.PaperText.Below.Trade.leafSetQ, "the same"), (`RangeLIS.PaperText.Below.Trade.oneSet, "the same"),
   (`RangeLIS.PaperText.Cube.cubePar, "the sizes of thm:cube, `S = ⌈n^(1/3)⌉` among them: given numbers, as in `cubePre`, where they are an argument"),
   (`RangeLIS.Gap.slotN, "the number of the cells for a list: a given number; the program computes it, too, and pays (`slotNums`)"),
   (`RangeLIS.PaperText.Sweep.sizeW, "the number of positions of the array of lem:sweeps: a given number; the program computes it, too, and pays (`parS`, `szS`)"),
   (`RangeLIS.PaperText.Cube.Gap.pushI, "a program with a proof for each read, equal to the one that is run; only in a theorem")] ++
  ([`rows, `wordsOf, `spO].map fun n => (`RangeLIS.PaperText.Cube.GrowList ++ n, "the random bits of a build as an array of numbers; one step for each bit is paid")) ++
  ([`Whole.unitCost, `Whole.cubeJobPrice, `Whole.cubeBudget, `partsT_k, `partsT_e, `Filled.unitCost, `Filled.cubeJobPrice].map fun n => (`RangeLIS.PaperText.Cube ++ n, "price")) ++
  ([`bindI, `layerI, `stagesI, `restI, `buildI].map fun n => (`RangeLIS.PaperText.Cube.Layer ++ n, "a program with a proof for each read, equal to the one that is run; only in a theorem"))

/-- **Written for any parts**: no roots. The checker reads `Filled.X` for them. They are not in `specs`: a program that calls one of them is a complaint. `partsT` is the record of the parts of the text; `scoresT` and `scoreBuildT` are roots.
`pickAfter`, `pickRunAt` are the same for the selector of a layer: the statement of lem:pick runs `pickT` on given events with given legs. `pickT` is a root.
`cubeFam`, `spaceFam` are records of programs, one for each length of the lists, as `partsT`: their fields are `GapList.preW`, `Whole.cubeAssignW`, `GapSpace.preL`, `GapSpace.stepB`, which are read, and `readBits`. -/
def generic : List Name :=
  [`cubePre, `cubeRun, `cubePreW, `cubeAssignW, `cubeRunW, `cubeScores, `cubeDict, `cubeBuilder, `cubeRowBuilder, `Parts.build, `Parts.scores, `libraryParts, `cubeAssign].map (`RangeLIS.PaperText.Cube.Whole ++ ·) ++ [`RangeLIS.PaperText.Cube.partsT] ++
  [`Gap.preW, `Gap.assignW, `Gap.runW, `Gap.pre, `Gap.assign, `Gap.run, `Gap.opW, `Gap.opsW, `Gap.ops, `GapList.preW,
   `GrowList.Fam.start, `GrowList.Fam.step, `GrowList.cubeFam, `GrowList.spaceFam, `GrowList.spE].map (`RangeLIS.PaperText.Cube ++ ·) ++ [`RangeLIS.PaperText.Sweep.Whole.preR, `RangeLIS.PaperText.Below.pickAfter, `RangeLIS.PaperText.Below.pickRunAt]

/-- **Given functions**: parameters that are functions, by name, with the reason. The values that they get are printed. -/
def givenFns : List (Name × String) :=
  [(`b2, "price of an event, in the type of the scores"), (`κ, "the key of an entry"), (`W, "the range of a window"), (`t, "one test of a window"),
   (`le, "one comparison"), (`J, "reading an array"), (`f, "one random bit; in `lowestT` the counted search tree of one row"), (`adv, "the adversary, not counted")]

/-! ### Part 1: types -/''')
t=rep(t,'''    if isProject env c then
      if (bodyOf env c).isNone''','''    if specs.any (·.1 == c) then return
    if isProject env c then
      if (bodyOf env c).isNone''')
# 4. tables: Fin a -> ... -> data, and the input array of the text
t=rep(t,'''  let t := (← withTransparency .all (whnf t)).consumeMData
  if t.isForall then
''','''  let t := (← withTransparency .all (whnf t)).consumeMData
  let table ← forallTelescopeReducing t fun xs b => do
    if (← dataWhy b .free (← read).memo).isSome then return false
    let ts ← xs.mapM (inferType ·)
    return ts.size > 0 && (ts.all (·.isAppOf `Fin) || (ts.size == 1 && ts[0]!.isConstOf `Nat && b == mkApp (mkConst `Option [0]) (mkConst `Int)))
  if table then return none
  if t.isForall then
''')
# 5. the stream of random bits that is not read yet, only as the field `rest` of `GrowSt`: on a machine it is a place in this stream
t=rep(t,'''        if keeps && (← isReader tx) then continue
''','''        if keeps && (← isReader tx) then continue
        if k == `RangeLIS.PaperText.Cube.GrowList.GrowSt.mk && tx.consumeMData.isConstOf `RangeLIS.PaperText.Cube.GrowList.Bits then continue
''')
t=rep(t,'''  if ← isProp t then return none
  let t := (← whnf t).consumeMData
  if t.isSort then return some "a type"''','''  if ← isProp t then return none
  let t := (← whnf t).consumeMData
  if t.isSort then return some "a type"''')
# 5a. arguments
t=rep(t,'''          if let some k ← isClass? t then fail s!"takes an instance of {k}"
''','''          let u ← x.fvarId!.getUserName
          if t.isAppOf `Inhabited then continue
          if t.isForall && givenFns.any (·.1 == u) then
            if ← forallTelescopeReducing t fun ys b => do return (← dataWhy b .free (← read).memo).isNone && (← ys.allM fun y => return (← dataWhy (← inferType y) .free (← read).memo).isNone) then continue
          if let some k ← isClass? t then fail s!"takes an instance of {k}"
''')
# 6. predicates in a record are propositions
t=rep(t,'''      if ← typeFormer (← inferType a) then unless ← isProp a do
''','''      if ← typeFormer (← inferType a) then unless (← isProp a) || (← forallTelescopeReducing (← inferType a) fun _ b => return b.isProp) do
''')
# 7. an array that is written out, `#[a, b]`: a list without a variable at its end
t=rep(t,'''  let some i := env.find? c | return
  match i with
  | .thmInfo _''','''  let some i := env.find? c | return
  if c == `List.toArray && as.size == 2 && isWritten as[1]! then return
  match i with
  | .thmInfo _''')
# 7a. numbers: every product, square, power and doubling in a recursion that a program computes.  No complaint, but a line in the list READ: each must be in Checks/Paper/paper_read.txt, with a reason
t=rep(t,'''/-- A constructor, field or case split of the type `s` is free''',r'''/-- Is `e` a number that is written out? -/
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

/-- A constructor, field or case split of the type `s` is free''')
t=rep(t,'''  if c == `List.toArray && as.size == 2 && isWritten as[1]! then return
''','''  product c as
  if c == `List.toArray && as.size == 2 && isWritten as[1]! then return
''')
# 7b. what is put into the field `rest` of `GrowSt`, the only function that a state may hold: in the list READ, too
t=rep(t,'''    if keepers.any (·.1 == k.induct) then stores k.induct k.numParams as e
''','''    if keepers.any (·.1 == k.induct) then stores k.induct k.numParams as e
    if k.induct == `RangeLIS.PaperText.Cube.GrowList.GrowSt && as.size == k.numParams + k.numFields then
      fail s!"STREAM {" ".intercalate (((← ppExpr as.back!).pretty.splitOn "\\n").map (·.trimAscii.toString))}"
''')
# the lines of the list READ are no complaints
t=rep(t,'''    unless r.bad.isEmpty do throwError "{n.getId} was rejected''','''    unless (r.bad.filter (!toRead ·)).isEmpty do throwError "{n.getId} was rejected''')
# 8. a case split by `if` in front of the ticks
t=rep(t,'''    if c == `PUnit.unit then return true
    let as := e.getAppArgs
''','''    if c == `PUnit.unit then return true
    let as := e.getAppArgs
    if (c == `ite || c == `dite) && as.size == 5 then return (← ticksFirst as[3]!) && (← ticksFirst as[4]!)
''')
t=rep(t,'''    if (← returnsSteps me) then for b in bodies do
''','''    if (← returnsSteps me) && !(([`RangeLIS.PaperText.Cube.textRun, `RangeLIS.PaperText.Cube.textRun._f, `RangeLIS.PaperText.Cube.runW, `RangeLIS.PaperText.Cube.runW._f] ++
      ([`Cube.Filled.Gap.runW, `Cube.Filled.Gap.run, `Cube.Gap.runL, `Cube.Gap.runO, `Cube.GapList.runS, `Cube.GapSpace.runE, `Sweep.Whole.runR, `Cube.GrowList.runG, `Cube.GrowList.readBits, `Below.Trade.oneDays, `Below.Trade.leafDays].flatMap fun n => [`RangeLIS.PaperText ++ n, (`RangeLIS.PaperText ++ n).str "_f"])).contains me) then for b in bodies do
''')
# 9. roots
t=rep(t,'''    if m.getRoot == `RangeLIS && !modelFiles.contains m then
      for n in d.constNames do if ← isRoot ops n then roots := roots.push n
''','''    if (`RangeLIS.PaperText).isPrefixOf m && !(m.toString.endsWith "Examples") then
      for n in d.constNames do unless specs.any (partOf env n ·.1) || generic.any (partOf env n) do if ← isRoot ops n then roots := roots.push n
  for n in FILLED do
    let n := `RangeLIS.PaperText.Cube.Filled ++ n
    unless ← isRoot ops n do throwError "{n} is no program"
    roots := roots.push n
'''.replace('FILLED', '[' + ', '.join('`' + x for x in FILLED) + ']'))
stop='  unless r.bad.isEmpty do throwError "not charged:\\n{"\\n".intercalate r.bad.toList}"\n'
t=rep(t,stop,'''  let here := fun (n : Name) => (`RangeLIS.PaperText).isPrefixOf n
  let filled := fun (n : Name) => (`RangeLIS.PaperText.Cube.Filled).isPrefixOf n
  let line := fun (a : Array String) => "\\n".intercalate (a.qsort (· < ·)).toList
  let mine := (roots.foldl (fun s x => if here (moduleOf env x) || filled x then s.insert (owner env x) else s) ({} : NameSet)).toList.toArray.map (·.toString)
  -- the values of the given functions
  let vals ← IO.mkRef ({} : NameMap (Array String))
  let pows ← IO.mkRef (#[] : Array String)
  for n in seen.toList do if let some e := bodyOf env n then
    givenValues vals e
    if here (moduleOf env n) || filled n then powers pows (owner env n) e
  let mut given := #[]
  for (u, why) in givenFns do given := given.push s!"{u} ({why}): {"; ".intercalate (((← vals.get).find? u).getD #[] |>.qsort (· < ·)).toList}"
  logInfo s!"PROGRAMS {mine.size}\\n{line mine}\\nHELPERS\\n{line ((r.helpers.toList.filter here).toArray.map (·.toString))}\\nGIVEN\\n{"\\n".intercalate given.toList}\\nPOWERS (each exponent was read)\n{line (← pows.get)}\nLATER (work that is paid in parts: who starts it, who goes on with it)\n{line (r.later.toList.toArray.map fun n => s!"defer: {n}")}\n{line (r.goesOn.toList.toArray.map fun n => s!"work: {n}")}
READ
{line (r.bad.filter toRead)}
COMPLAINTS {(r.bad.filter (!toRead ·)).size}\n{line (r.bad.filter (!toRead ·))}"
  if true then return
''')
t=rep(t,'/-! ### Part 1: types -/','''/-- A line for the list READ, no complaint. -/
def toRead (b : String) : Bool := (b.splitOn ": NUMBER ").length > 1 || (b.splitOn ": STREAM ").length > 1

/-- Is the list `e` written out, `[a, b, …]`? -/
partial def isWritten (e : Expr) : Bool := let e := e.consumeMData; e.isAppOfArity `List.nil 1 || e.isAppOfArity `List.cons 3 && isWritten e.appArg!

/-! ### Part 1: types -/''')
t=rep(t,'elab "#charges" : command','''/-- What the parameters of the list `givenFns` get in the calls inside of `e`; variables are left out. -/
partial def givenValues (out : IO.Ref (NameMap (Array String))) (e : Expr) : MetaM Unit := do
  match e with
  | .lam .. => lambdaTelescope e fun _ b => givenValues out b
  | .letE n t v b _ => do givenValues out v; withLetDecl n t v fun x => givenValues out (b.instantiate1 x)
  | .mdata _ b | .proj _ _ b => givenValues out b
  | .app .. =>
    let f := e.getAppFn; let as := e.getAppArgs
    if let some c := f.constName? then
      let env ← getEnv
      if ((`RangeLIS.PaperText).isPrefixOf c || (`RangeLIS.Charges).isPrefixOf c) && (bodyOf env c).isSome then
        let us ← forallTelescopeReducing (env.find? c).get!.type fun xs _ => xs.mapM fun x => do return (← x.fvarId!.getUserName, (← inferType x).isForall && !(← typeFormer (← inferType x)))
        for h : i in [0:us.size] do
          let (u, isFn) := us[i]
          if isFn && givenFns.any (·.1 == u) && i < as.size then
            let a := as[i]!.consumeMData.eta
            unless a.isFVar do
              let s := (((← ppExpr a).pretty.splitOn "\\n").map (·.trimAscii.toString)) |> " ".intercalate
              out.modify fun m => let l := (m.find? u).getD #[]; if l.contains s then m else m.insert u (l.push s)
    givenValues out f
    for a in as do unless ← isProof a do givenValues out a
  | _ => return

/-- All terms `a ^ b` that are computed inside of `e`, with the definition. -/
partial def powers (out : IO.Ref (Array String)) (n : Name) (e : Expr) : MetaM Unit := do
  if ← isProof e then return
  if ← typeFormer (← inferType e) then return
  match e with
  | .lam .. => lambdaTelescope e fun _ b => powers out n b
  | .letE m t v b _ => do powers out n v; withLetDecl m t v fun x => powers out n (b.instantiate1 x)
  | .mdata _ b | .proj _ _ b => powers out n b
  | .app .. =>
    if e.isAppOf `HPow.hPow then
      let s := s!"{n}: {(← ppExpr e).pretty}"
      out.modify fun l => if l.contains s then l else l.push s
    powers out n e.getAppFn
    for a in e.getAppArgs do powers out n a
  | _ => return
''' + FILL + '''
elab "#charges" : command''')
TEST = '''
/-! Self-test: programs with work that is not charged. Each must be refused for its reason. `Mut.price` computes a price: only PaperComputes.lean sees it. -/
open RangeLIS RangeLIS.Steps RangeLIS.PaperText RangeLIS.PaperText.Cube
namespace Mut
def ok1 (a : Array ℕ) (t : ℕ → Bool) : Steps Bool := do tick; return t a[0]!
def useOk (a b : Array ℕ) : Steps Bool := ok1 a (fun w => decide (w < b[1]!))
def ok3 : ℕ → Steps ℕ
  | 0 => do tick; return 0
  | n+1 => if n = 5 then (do tick; return 1) else do tick; ok3 n
def ok4 (n : ℕ) : Steps (Array ℕ) := do tick; return #[0, n]
/-! The stream of random bits is allowed as the field `rest` of `GrowSt` only, and only moved on by a number that is known. In any other place it would be a set of numbers that changes in one step: `subsetSum` solves subset sum with one step for each number. -/
def ok5 (s : GrowList.GrowSt (GrowList.cubeFam 1 fun _ => 1)) (k : ℕ) : Steps (GrowList.GrowSt (GrowList.cubeFam 1 fun _ => 1)) := do tick; return { s with rest := fun i => s.rest (i + k) }
def skip (s : GrowList.GrowSt (GrowList.cubeFam 1 fun _ => 1)) (l : List ℕ) : Steps (GrowList.GrowSt (GrowList.cubeFam 1 fun _ => 1)) := do tick; return { s with rest := fun i => s.rest (i + l.length) }
structure Row where
  rest : GrowList.Bits
def union (s t : Row) : Steps Row := do tick; return ⟨fun i => if s.rest i = 1 then 1 else t.rest i⟩
def sums : List ℕ → GrowList.Bits → Steps GrowList.Bits
  | [], w => do tick; return w
  | a :: l, w => do tick; sums l (fun i => if i < a then w i else if w i = 1 then 1 else w (i - a))
def subsetSum (l : List ℕ) (t : ℕ) : Steps Bool := do tick; let w ← sums l (fun i => if i = 0 then 1 else 0); return decide (w t = 1)
/-- `k ^ 2` rounds of the loop in a statement for one step -/
def freeLoop {σs σl τ : Type} (K : BelowHalf.Piece.Inner σs σl) (O : Below.PickOps σl τ) (y : Below.Trade.LeafQ σs σl τ) (es : List Below.Ev) (k : ℕ) : Steps (Below.Trade.LeafQ σs σl τ) := do tick; Below.Trade.leafDays K O y es (k * k)
def tail (l : List ℕ) : Steps (Array ℕ) := do tick; return (0 :: l).toArray
def walk (a : Array ℕ) (l : List ℕ) : Steps Bool := ok1 a (fun w => decide (l.length < w))
def long (l : List ℕ) : Steps (Array ℕ) := do tick; return l.toArray
def branch : ℕ → Steps ℕ
  | 0 => do tick; return 0
  | n+1 => if n = 5 then branch n else do tick; branch n
def tab {Q : ℕ} (χ : Fin Q → ℕ) (q : Fin Q) : Steps ℕ := do tick; return χ q
def table {Q : ℕ} (l : List ℕ) (q : Fin Q) : Steps ℕ := tab (fun _ => l.sum) q
def power (n : ℕ) : Steps ℕ := do tick; return n ^ 2
def unknown (l : List ℕ) (g : ℕ → ℕ) : Steps ℕ := do tick; return g 1
def inBind (l : List ℕ) : Steps (Option ℕ) := do tick; return (l.head?).bind fun x => some (l.length + x)
/-! Work that is paid in parts: `okRound` is a round of a job; then hidden work inside of `defer`, in the question whether the job is ready, in the log, in the budget; and what is not paid is looked at. -/
def okRound (r : Cube.Ring ℕ) (d : Corridor.Later ℕ) : Steps (Corridor.Later ℕ × Cube.Ring ℕ) := do
  tick
  match d.take? with
  | none => do let d' ← Corridor.Later.work 5 d; return (d', r)
  | some s => match r.pop? with
    | none => return (d, r)
    | some (x, r') => do let d' ← Corridor.Later.work 5 (.defer (do tick; return s + x)); return (d', r')
def inDefer (l : List ℕ) : Steps (Corridor.Later ℕ) := do tick; return .defer (do tick; return l.sum)
def forDefer (l : List ℕ) (g : ℕ → Steps ℕ) : Steps (Corridor.Later ℕ) := do tick; return .defer (g l.length)
def readyAll (r : Cube.Ring ℕ) (d : Corridor.Later ℕ) : Option ℕ := if r.a.all (· == 0) then d.take? else none
def inReady (r : Cube.Ring ℕ) (d : Corridor.Later ℕ) : Steps (Option ℕ) := do tick; return readyAll r d
def popShift (r : Cube.Ring ℕ) : Option (ℕ × Cube.Ring ℕ) := if r.len = 0 then none else some (r.a[0]!, ⟨r.a.extract 1 r.a.size, 0, r.len - 1⟩)
def inPop (r : Cube.Ring ℕ) : Steps (Option (ℕ × Cube.Ring ℕ)) := do tick; return popShift r
noncomputable def inBudget (c : Par) (Q : ℕ) (l : List ℕ) (d : Corridor.Later ℕ) : Steps (Corridor.Later ℕ) := Corridor.Later.work (cubeBudget c (Q + l.length)) d
def ownBudget (n : ℕ) (d : Corridor.Later ℕ) : Steps (Corridor.Later ℕ) := Corridor.Later.work (Nat.log 2 n) d
def early (d : Corridor.Later ℕ) : Steps ℕ := do tick; return d.result
def readyEarly (r : Cube.Ring ℕ) (d : Corridor.Later ℕ) : Option ℕ := if r.len = 0 then some d.result else none
def viaReady (r : Cube.Ring ℕ) (d : Corridor.Later ℕ) : Steps (Option ℕ) := do tick; return readyEarly r d
def rest (d : Corridor.Later ℕ) : Steps (Corridor.Later ℕ) := do tick; Corridor.Later.work d.unpaid d
def apart (d : Corridor.Later ℕ) : Steps ℕ := do tick; match d with | ⟨x, _⟩ => return x
def finished (d : Corridor.Later ℕ) : Steps (Corridor.Later ℕ) := do tick; return { d with unpaid := 0 }
def free (d : Corridor.Later ℕ) : Steps (Option ℕ) := do tick; return (Corridor.Later.work 1000 d).val.take?
/-! Each line of the list READ needs a reason: a number that is squared in each round, one that is doubled in each round, and a stream that gets one layer more in each round (`sumsRest`: the next stream asks the one before it, twice). A record with a function in a state is refused anyway. -/
def blow : ℕ → ℕ → Steps ℕ
  | 0, x => do tick; return x
  | n+1, x => do tick; blow n (x * x)
def double : ℕ → ℕ → Steps ℕ
  | 0, x => do tick; return x
  | n+1, x => do tick; double n (2 * x)
def sumsRest : List ℕ → GrowList.GrowSt (GrowList.cubeFam 1 fun _ => 1) → Steps (GrowList.GrowSt (GrowList.cubeFam 1 fun _ => 1))
  | [], s => do tick; return s
  | a :: l, s => do tick; sumsRest l { s with rest := fun i => if i < a then s.rest i else s.rest (i - a) }
def keepF (i : ℕ) (x : _root_.Mut.TF i) : Steps (_root_.Mut.TF i) := do tick; return x
structure Act where
  f : ℕ → ℕ
def wrapAct (s : Act) (a : ℕ) : Steps Act := do tick; return ⟨fun i => s.f i + a⟩
end Mut
#rejected Mut.blow "NUMBER SQUARE x , x" Mut.double "NUMBER DOUBLE 2 , x" Mut.sumsRest "STREAM fun i => if i < a then s.rest i else s.rest (i - a)" Mut.wrapAct "returns a function" Mut.keepF "takes a function in"
#accepted Mut.ok1 Mut.useOk Mut.ok3 Mut.ok4 Mut.ok5 Mut.okRound
#rejected Mut.walk "List.length is not charged" Mut.long "List.toArray is not charged" Mut.tail "List.toArray is not charged" Mut.skip "List.length is not charged" Mut.branch "tick" Mut.table "List.sum is not charged" Mut.power "instHPow is not charged"
  Mut.unknown "takes a function that is not counted" Mut.inBind "List.length is not charged"
  Mut.union "a function" Mut.sums "a function" Mut.subsetSum "a function" Mut.freeLoop "leafDays"
#rejected Mut.inDefer "List.sum is not charged" Mut.forDefer "List.length is not charged" Mut.inReady "Array.all is not charged" Mut.inPop "Array.extract is not charged"
  Mut.inBudget "List.length is not charged" Mut.ownBudget "Nat.log is not charged" Mut.early "looks into work that is not paid" Mut.viaReady "looks into work that is not paid"
  Mut.rest "looks into work that is not paid" Mut.apart "looks into work that is not paid" Mut.finished "looks into work that is not paid" Mut.free "drops the steps of a computation"

/-! The states of `textT` with their types filled in: data, no functions. `highA`, `lowA`, `leafT` are written for any types, so the checker says for them "a type that is an argument". `wrong` is a control: a state with a function in it. -/
namespace Whole
open RangeLIS RangeLIS.Steps RangeLIS.BelowHalf.Frame RangeLIS.PaperText.Below RangeLIS.PaperText.Below.All
def high (s : (highA smallT).State) : Steps (ℤ × ℤ) := do tick; return s.1
def low (s : (lowA smallT).State) : Steps ℤ := do tick; return s.1.x₁
def leaf (s : (leafT smallT).State) : Steps ℕ := do tick; return s.age
def all (s : (textT 1 1 1 1).State) : Steps ℕ := do tick; return s.1.s
def wrong (s : (highA smallT).State × (ℕ → ℕ)) : Steps (ℤ × ℤ) := do tick; return s.1.1
/-- a control for `#fill`: a program that calls a program for any parts is refused -/
noncomputable def anyParts (c : Par) (h : 1 ≤ c.S) (Q : ℕ) (T : Cube.Whole.CubeState partsT c h Q) (t : ℕ) := Cube.Whole.cubeRun partsT c h Q T (fun _ => (0, 0)) t
end Whole
#accepted Whole.high Whole.low Whole.leaf Whole.all
#rejected Whole.wrong "takes a function that is not counted" Whole.anyParts "returns a function that is not counted"

/-! The same for `tradeText` (free `S`), whose parts `leafQ`, `lowU`, `highV` are written for any types and `textQ` for any file; for the lists; and for the lists of any length, whose programs get a family of structures and a number for each `ℓ`. -/
namespace WholeQ
open RangeLIS RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.PaperText.Below RangeLIS.PaperText.Below.Trade RangeLIS.PaperText.XGap
def fileT (leaf low high : Frame.TermOps) (K e a c S : ℕ) : Service (List Bool) := TextFile.serviceT (indexQ (epochQ leaf low high) K e a c S)
def fileL (leaf low high : Frame.TermOps) (K e a c S : ℕ) : Service (List Bool) := service (indexQ (epochQ leaf low high) K e a c S)
def leaf (s : leafText.State) : Steps ℕ := do tick; return s.age
def low (s : lowText.State) : Steps ℤ := do tick; return s.1.x₁
def high (_ : highText.State) : Steps ℕ := do tick; return 0
def all (s : (tradeText 1 1 1 1 2).State) : Steps ℕ := do tick; return s.1.s
def trade (s : (listTrade 1 1 1 1 2 2 0).State) : Steps ℕ := do tick; return s.1.w
def line (s : (listLine 1 2).State) : Steps ℕ := do tick; return s.1.w
def worst (s : (listWorst 1 2).State) : Steps ℕ := do tick; return s.1.w
def grow (s : (growTrade 1 1 1 (fun _ => 1) 2 0).State) : Steps ℕ := do tick; return s.lay.w
def cubeL (s : Cube.GrowList.GrowSt (Cube.GrowList.cubeFam 1 fun _ => 1)) : Steps ℕ := do tick; return s.size
def spaceL (s : ℕ × (Cube.GrowList.spaceFam 1 1).St 2) : Steps ℕ := do tick; return s.1
def wrong (s : leafText.State × (ℕ → ℕ)) : Steps ℕ := do tick; return s.1.age
def wrongL (s : (listLine 1 2).State × (ℕ → ℕ)) : Steps ℕ := do tick; return s.1.1.w
/-- a control: a program that runs the frame of lem:pick -/
def frame {σ : Type} (O : PickOps σ ℕ) (q : PickBox) (L : PickLegs σ) (s : σ) (r : PickReport) (t : ℕ) := pickAfter O q L (fun _ => s) (fun _ => r) 0 t
end WholeQ
#accepted WholeQ.fileT WholeQ.fileL WholeQ.leaf WholeQ.low WholeQ.high WholeQ.all WholeQ.trade WholeQ.line WholeQ.worst WholeQ.grow WholeQ.cubeL WholeQ.spaceL
#rejected WholeQ.wrong "takes a function that is not counted" WholeQ.wrongL "takes a function that is not counted" WholeQ.frame "takes a function that is not counted"
'''
# names in the lists of Charges.lean that this project does not have are skipped (they allow nothing); those of this folder must exist
t = rep(t, '  for n in all do unless env.contains n do throwError "no declaration {n}"', '  for n in all do unless env.contains n || !(`RangeLIS.PaperText).isPrefixOf n do throwError "no declaration {n}"')
open(sys.argv[2], 'w').write(t + end + '\nset_option linter.unusedVariables false\n#charges\n' + TEST)
