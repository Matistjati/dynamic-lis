"""The tests of RangeLIS/Short that run: programs against brute force, with planted errors.  in the root of the project:   python3 -B Checks/Short/short_runs.py quick|full [JOBS]
Every run is one process with one core.  Its output, without times and warnings, must be the section of that name in Checks/Short/short_runs.ref (all random numbers are fixed): the numbers of questions, of wrong answers and of planted errors
that were noticed.  A reference is written only by hand (`python3 -B Checks/Short/short_runs.py write quick|full [JOBS]`), after it was read: no wrong answer without a planted error, and every planted error noticed.
The runner is that of the curve (Checks/Curve/curve_runs.py) with another table of runs, another folder and another reference; each change must find its place."""
import sys
t = open('Checks/Curve/curve_runs.py').read()
a, b = t.index("RUNS = {}"), t.index("REF = 'Checks/Curve/curve_runs.ref'")
TABLE = '''RUNS = {}  # name -> (tier, file, arguments of main or None for #eval, environment)
def run(tier, name, file=None, args=None, **env): RUNS[name] = (tier, file or name, args, env)
for f in ('AlongTest BottomTest ClaimsTest ClockTest CrossTest FixedTestRun0 FixedTestRun1 FixedTestRun2 FixedTestRun3 GroupHighRunA GroupHighRunB GroupHighRunC GroupTestRun0 GroupTestRun1 GroupTestRun2 GroupTestRun3 LeafTest '
          'LeafTestRunA LeafTestRunB LeafTestRunC LeafTestRunD LeafTestRunE LeafTestRunF LegRectsTest LegRun LowRun LowRunCuts OldRowTest QueryTestRun0 QueryTestRun1 QueryTestRun2 QueryTestRun3 SweepTestRun1 SweepTestRun2 SweepTestRun3 SweepTestRun4 UnitTest').split(): run('quick', f)
run('quick', 'UniCheat')   # the same for the program that is one for all n
run('quick', 'Cheat')   # a proof: a program that never counts a step fulfils `CurveShort`, too
for f in 'ClockMutantRun OldRowMutant'.split(): run('quick', f)   # proofs, not runs: programs that do too much work, or a wrong price, for which the statement is false
# steps counted against the bound of the procedure, step by step; the planted programs that do more work must exceed it, by more at the larger size
for f in ('BottomCostMutants LeafCostMutants LeafCostMutantsB UnitCostMutants LegCostTest LegCostMutants LowCostTest CrossCostTest QueryCostTest QueryCostMutants '
          'CalcCostMutants SweepCostMutants').split(): run('quick', f)
# compiled programs, since the interpreter is too slow
for m in (0, 1, 3): run('full', f'advance-hard-{m}', 'AdvanceTestMain', [str(m)] + '8 8 3 6'.split(), native='1')   # planted error m (0: none), slots, points, periods, seed
for n, a in {'right': '1 6 2', 'marks': '0 6 2 12 2', 'sites': '0 6 2 12 2'}.items(): run('full', f'advance-cost-{n}', 'AdvanceCostMain', [n] + a.split(), native='1')
for n, a in {'whole-2': '2 2 2 2 1 2 0 1 0 9 9 60 24 0 1 1 5 1 1 9 5 4', 'whole-4': '4 2 2 2 1 2 0 1 0 9 9 60 24 0 1 1 5 1 1 9 5 4'}.items(): run('full', n, 'WholeMain', a.split(), native='1')   # arguments: WholeRun.lean
# is a wrong answer of the whole program a miss of all layers, as it may happen for such small numbers, or a fault?  Judged by short_miss.py, which computes the layers itself; the errors 10 to 12 (lost pivots, one random number for all, no suspension) are misses for the older verdict of WholeRun.lean
for n, a in {'real-1': '4 2 4 2 2 10 0 0 0 1 120 150 400 2 4 1 8 1 6 9 0 10 9 1 1 0 0', 'real-2': '2 2 3 2 1 14 0 0 1 3 12 60 20 4 82 1 4 1 4 9 5 5 0 1 0 0 0', 'dense': '4 2 4 2 2 10 0 0 0 1 120 150 400 2 4 1 8 1 6 9 0 10 9 1 1 0 1',
             'bad10': '4 2 3 2 2 6 10 0 0 1 100 150 200 2 3 1 8 1 6 9 0 10 9 1 1 0 0', 'bad11': '4 2 3 2 2 6 11 0 0 1 100 150 200 2 2 1 8 1 6 9 0 10 9 1 1 0 0', 'bad12': '4 2 2 2 1 3 12 0 0 1 60 200 200 0 3 1 8 1 4 9 0 10 9 1 1 0 0'}.items(): run('full', f'miss-{n}', 'MissMain', a.split(), native='1')
'''
def rep(x, y, n):
    global t
    assert t.count(x) == n, (t.count(x), x); t = t.replace(x, y)
t = t[:a] + TABLE + t[b:]
rep("'Checks/Curve/curve_runs.ref'", "'Checks/Short/short_runs.ref'", 1); rep("'.lake/curve_runs'", "'.lake/short_runs'", 1); rep('Tests/Curve/', 'Tests/Short/', 2)
rep('Tests.Curve.', 'Tests.Short.', 3); rep(r'Tests\.Curve\.', r'Tests\.Short\.', 1); rep('RangeLIS.Curve.All', 'RangeLIS.Short.All', 1); rep('CURVE RUNS', 'SHORT RUNS', 4)
# two native programs, each linked once; they need a large stack
rep("    if any(RUNS[n][3].get('native') for n in names):", "    for NATIVE in sorted({RUNS[n][1] for n in names if RUNS[n][3].get('native')}):", 1)
rep("c = [f'.lake/{f}'] + a; env = {}", """c = ['bash', '-c', 'ulimit -s unlimited; exec "$0" "$@"', f'.lake/{f}'] + a; env = {}
    if f == 'MissMain': c[2] = f'ulimit -s unlimited; "$0" "$@" > {OUT}/{n}.o 2> {OUT}/{n}.e && python3 -I Checks/Short/short_miss.py {OUT}/{n}.o {OUT}/{n}.e'""", 1)
exec(compile(t, 'Checks/Curve/curve_runs.py', 'exec'))
