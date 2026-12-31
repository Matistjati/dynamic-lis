# read by curve_charges.py; the reasons in words are in curve_charges.md
# constant-time functions of the library
FREE = '''instInhabitedNat instInhabitedOption instInhabitedProd instInhabitedList instInhabitedPUnit Array.instInhabited Option.bind Option.elim Option.any Option.all Bool.or Bool.xor bne
instBEqOfDecidableEq instDecidableEqFin instDecidableEqProd Option.instDecidableEq List.instDecidableEqNil inferInstance Sum.elim Sum.getLeft? Sum.getRight? List.headD List.tail Int.natAbs Nat.pair Eq.ndrec'''.split()
C = 'RangeLIS.Curve.'
POW = ['instHPow', 'NPow.toPow', 'Monoid.toNatPow', 'Nat.instMonoid', 'Int.instMonoid']
ACCEPTED = []
def acc(ds, fs, why):
    for d in ds.split():
        for f in (fs if isinstance(fs, list) else [fs]): ACCEPTED.append((C + d, f, why))
acc('Ind.Logs.Count.addT Ind.Logs.Count.uptoT High.renew Stab.askT Stab.putT', POW, 'a power of two whose exponent is a level: one shift')
acc('Ind.Logs.plansT Ind.Logs.startT Ind.Logs.binsOf Little.siteOf Ind.Tall.birthT Ind.Tall.period Low.period Rates.cap Ind.Par.num Top.drawT', POW, 'the exponent is a number that is written out (2, 3, 5 or 6)')
acc('Ind.Comp.pushT', 'Array.push', 'one more cell of an array, one step (amortised: doubling)')
acc('Pass.layerT Pass.plantT One.Call.search', 'List.range', 'the list 0, 1, ... goes to a pass that pays for each element')
acc('logT', "List.range'", 'the same')
acc('Little.highRetireT Little.smallBuildT One.onceT Ind.Tall.zerosT Ind.Tall.closeT', 'Array.toList', 'the array goes as a list to a pass that pays for each element')
acc('solveT fixedT', 'Nat.log', 'the number of rounds, after lenL or a pass over the same list has been paid: halving takes no more steps')
acc('Low.Layered.seams', ['List.instAppend', 'instHAppendOfAppend'], 'two lists of at most one element')
acc('Little.High.stands Ind.Tall.kit', 'List.mapIdx', 'one record for each layer; each taker passes over the whole list and pays for each element, also when it wants one layer (`wholeT`); all takers are in curve_takers.txt')
# only statements use these; a program that calls one is a complaint
SPECS = [C + x for x in '''Low.lifeScreen Little.triAt Little.Tri.cell Few.quadAt Rates.runT High.mx High.ideal High.trials High.Wk.r High.Wk.v High.Wk.ts Ind.Comp.adoptAt Ind.Comp.depthOf Ind.Comp.smallLife Ind.Comp.storeL Ind.Comp.sense
Ind.depthOf Ind.takeAll Ind.flatItem Ind.layerItem One.layersOf One.cellOf RawS.all legFirst legSecond patchOf stripe Ind.Comp.Honest.triL Ind.Comp.Honest.cellL Ind.Comp.Honest.seenBy
Ind.SmallTool.one Ind.FlatKit.one Ind.HighKit.one Ind.legOf Leg.on Rates.Epoch.free
Little.toolNears Little.siteAt Little.shutOf Ind.Comp.closed Ind.Comp.told Ind.Comp.turned Ind.Tall.coreOf Ind.Tall.kidsOf Ind.Tall.verOf Ind.Tall.wayT Ind.Tall.waysOf Ind.Tall.cutsOf Ind.Tall.namesOf Ind.Tall.slotOf Ind.Tall.nameOf Ind.Tall.tallOf
Ind.Tall.treeT Low.backs Low.fronts Low.raws Low.askT Pass.Nest.roles'''.split()] + ['RangeLIS.BelowHalf.Sel.pureSrc', 'RangeLIS.BelowHalf.Sel.loOf']
SPECPRE = [C + 'TRun']
SPECTYPES = 'RangeLIS.Curve.Ind.Truth RangeLIS.Curve.Ind.Script RangeLIS.Curve.Ind.Meaning RangeLIS.Curve.Ind.Spec RangeLIS.Curve.Ind.Sense Finset Set Real Filter'.split()
