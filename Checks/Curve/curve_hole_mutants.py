"""Do the tests DoorSizeHoles, KSizeHighHoles and KSizeFindHoleTest notice a number that is taken out of a predicate?  in the root of the project, after `lake build Curve`:   python3 -B Checks/Curve/curve_hole_mutants.py [JOBS]
Each test is compiled with a copy of the definitions from the library, once unchanged (must compile) and once for each number with that number taken out (must fail)."""
import concurrent.futures as cf, os, re, subprocess, sys
L = 'RangeLIS/Curve/'; OUT = '.lake/hole_mutants'
def text(file, name):
    m = re.search(r'^(?:noncomputable )?(?:def|theorem) ' + re.escape(name) + r'\b.*?(?=\n\n|\Z)', open(L + file + '.lean').read(), re.M | re.S); return m[0]
T = {'DoorSizeHoles': ('namespace RangeLIS.Curve.Size.Holes', 'open RangeLIS.Curve.Top (seedN capsN)\n', [('DoorSizeFrame', 'frameN'), ('DoorSizeWhole', 'stateN'), ('DoorSizeCurve', 'FrameIn')],
        {'credit': (' ∧ credit ≤ P', ' ∧ True'), 'file': ('PaperText.Below.All.Num.file Z σ.1', 'True')}),
     'KSizeHighHoles': ('namespace RangeLIS.Curve.Size.High.Holes', '', [('KSizeHighDefs', 'nestIn'), ('KSizeHighDefs', 'nestIn_row')],
        {'w of a row': ('(|w| ≤ B ∧', '(True ∧'), 'g of a row': ('(g : ℤ) ≤ B ∧', 'True ∧'), 'n₁ of a row': ('|n₁| ≤ B)', 'True)')}),
     'KSizeFindHoleTest': ('namespace RangeLIS.Curve.Size', '', [('KSizeFindFlat', 'flatN'), ('KSizeFindCell', 'cellN'), ('KSizeFindSpace', 'itemN'), ('KSizeFindSpace', 'stN')],
        {'versions, flat': ('def flatN (c : Quest.Flat) : List ℤ := (c.L.size : ℤ) ::', 'def flatN (c : Quest.Flat) : List ℤ :='), 'versions, layer': ('birthN c.K ++ (c.L.size : ℤ) ::', 'birthN c.K ++')})}
def make(t, change):
    ns, pre, defs, _ = T[t]; s = open(f'Tests/Curve/{t}.lean').read()
    d = '\n\n'.join(text(*x) for x in defs)
    if t == 'DoorSizeHoles': d = re.sub(r'\bFrame A\b', 'Top.Frame A', re.sub(r'\bFileT\b', 'PaperText.Below.TextFile.FileT', d))     # names that the test does not open
    if change:
        if change[0] not in d: raise SystemExit(f'CURVE HOLES FAILED: {t}: the definition has changed: {change[0]}')
        d = d.replace(*change)
    new = 'namespace RangeLIS.Curve.Size.Copy' if t == 'KSizeFindHoleTest' else ns
    s = s.replace(ns + '\n', new + '\n', 1)
    if new != ns: s = s.replace('end RangeLIS.Curve.Size', 'end RangeLIS.Curve.Size.Copy')
    i = s.index('/-- ', s.index(new)); return s[:i] + 'section\nvariable {A : RangeLIS.Curve.Ind.Maker}\n' + pre + d + '\nend\n\n' + s[i:]
def one(x):
    t, k, change = x; f = f'{OUT}/{t}_{k or "control"}.lean'.replace(' ', '_').replace(',', ''); open(f, 'w').write(make(t, change))
    r = subprocess.run(['lake', 'env', 'lean', f], capture_output=True, text=True, env={**os.environ, 'LEAN_NUM_THREADS': '1'}); return t, k, r.returncode, [l for l in r.stdout.split('\n') if ': error' in l]
os.makedirs(OUT, exist_ok=True)
J = [(t, k, c) for t in T for k, c in [(None, None), *T[t][3].items()]]; bad = 0
with cf.ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 3) as ex:
    for t, k, code, err in ex.map(one, J):
        ok = (code == 0) == (k is None); bad += not ok; print(f'{t}, {"unchanged" if k is None else "without " + k}: {"compiles" if code == 0 else "fails"}{"" if ok else "  WRONG"}'); print('\n'.join('   ' + e[:200] for e in err[:3])) if err else None
print('CURVE HOLES FAILED' if bad else f'CURVE HOLES OK: 3 tests, {sum(k is not None for _, k, _ in J)} changed predicates noticed'); sys.exit(bad > 0)
