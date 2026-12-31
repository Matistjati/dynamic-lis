"""The tests of RangeLIS/Curve that run: programs against brute force, with planted errors.  in the root of the project:   python3 -B Checks/Curve/curve_runs.py quick|full [JOBS]
Every run is one process with one core.  Its output, without times and warnings, must be the section of that name in Checks/Curve/curve_runs.ref (all random numbers are fixed): the numbers of questions, of wrong answers and of planted errors
that were noticed.  A reference is written only by hand (`python3 -B Checks/Curve/curve_runs.py write quick|full [JOBS]`), after it was read: no wrong answer without a planted error, and every planted error noticed."""
import concurrent.futures as cf, os, re, subprocess, sys, time
RUNS = {}  # name -> (tier, file, arguments of main or None for #eval, environment)
def run(tier, name, file=None, args=None, **env): RUNS[name] = (tier, file or name, args, env)
for f in 'ERightTest ESelPTest ETopCheck HTestA HTestB0 HTestB1 HTestB2 HTestB3 HTestB4 OLifeTest OTest PRoleTest PTest RTry RTryIndex RTryJoint RTryMany HonestQuick'.split(): run('quick', f)
for f in 'DoorSizeHoles KSizeHighHoles KSizeFindHoleTest'.split(): run('quick', f)   # proofs, not runs: a number 10^100 in the state makes each predicate of curve_sized false; if a field is taken out of a predicate, its proof fails
for f in ['HonestTryA'] + [f'HonestTryR{i}' for i in range(16) if i != 9]: run('full', f)
for b in range(6): run('quick', f'STestRun-{b}', 'STestRun', [b, 60, 12])
for b in range(7): run('full', f'STestRawRun-{b}', 'STestRawRun', [b, 100, 31])
run('full', 'RTryLayer-0', 'RTryLayer', [], ERR='0')
for e in (1, 2, 3, 4, 5): run('full', f'RTryLayer-{e}', 'RTryLayer', [], ERR=str(e))
run('full', 'PCellRun')
run('full', 'TRunAll', 'TRunAll', [])
# The answers of the composed step (two levels, all real tools) against brute force; compiled, since the interpreter is too slow.  Arguments: S n events m ex bad near from to (HonestAns.lean); `bad` is the planted error.
NATIVE = 'HonestAnsMain'
for n, a in {'answers-low': '2 8 4 0 0 0 0 1 3', 'answers-low-10': '2 10 5 0 0 0 0 1 3', 'answers-low-bad3': '2 10 5 0 0 3 0 1 2', 'answers-high': '2 8 4 0 0 0 1 1 2', 'answers-high-10': '2 10 5 0 0 0 1 1 2', 'answers-high-bad1': '2 10 5 0 0 1 1 1 2',
             'answers-names': '8 8 4 1 2 0 0 1 6', 'answers-names-bad5': '8 8 4 1 2 5 0 1 6'}.items(): run('full', n, NATIVE, a.split(), native='1')
REF = 'Checks/Curve/curve_runs.ref'; OUT = '.lake/curve_runs'
def one(n):
    tier, f, a, env = RUNS[n]; t = time.time()
    c = ['lake', 'env', 'lean'] + (['--run'] if a is not None else []) + [f'Tests/Curve/{f}.lean'] + [str(x) for x in a or []]
    if env.get('native'): c = [f'.lake/{f}'] + a; env = {}
    try:
        r = subprocess.run(c, capture_output=True, text=True, env={**os.environ, 'LEAN_NUM_THREADS': '1', **env}, timeout=3000 if tier == 'full' else 600); o, code = r.stdout + r.stderr, r.returncode
    except subprocess.TimeoutExpired: o, code = 'TIMEOUT', 99
    o = re.sub(r'^Tests/\S+: (?=info)', '', o, flags=re.M)
    out, skip = [], False
    for l in o.split('\n'):
        if re.search(r': warning|^warning', l): skip = True; continue
        if re.match(r'(info|error|\S+: error)', l): skip = False
        if skip and (not l.strip() or l.startswith(('Note:', 'Hint:', ' '))): continue
        skip = False
        if re.fullmatch(r'(info: )?\d+ ms', l.strip()) or not l.strip(): continue
        out.append(re.sub(r'\b\d+ ms\b', '_ ms', l.rstrip()))
    open(f'{OUT}/{n}.out', 'w').write('\n'.join(out) + '\n')
    return n, code, '\n'.join(out), time.time() - t
def main(a):
    write = a[0] == 'write'; a = a[1:] if write else a
    tier, jobs = a[0], int(a[1]) if len(a) > 1 else 4
    os.makedirs(OUT, exist_ok=True)
    names = [n for n in RUNS if RUNS[n][0] == tier]
    helpers = sorted({'Tests.Curve.' + m for n in names for m in re.findall(r'^import Tests\.Curve\.(\w+)', open(f'Tests/Curve/{RUNS[n][1]}.lean').read(), re.M)})
    b = subprocess.run(['lake', 'build', 'RangeLIS.Curve.All'] + helpers, capture_output=True, text=True)
    if b.returncode: print(b.stdout[-1500:]); print('CURVE RUNS FAILED: lake build'); return 1
    if any(RUNS[n][3].get('native') for n in names):
        for c in (['lake', 'build', f'Tests.Curve.{NATIVE}:c'], ['python3', '-B', 'Checks/Curve/curve_link.py', f'Tests.Curve.{NATIVE}', f'.lake/{NATIVE}', str(jobs)]):
            b = subprocess.run(c, capture_output=True, text=True)
            if b.returncode: print((b.stdout + b.stderr)[-1500:]); print('CURVE RUNS FAILED: the native program'); return 1
    ref = {}
    if os.path.exists(REF):
        for s in re.split(r'^== ', open(REF).read(), flags=re.M)[1:]: k, v = s.split('\n', 1); ref[k] = v.rstrip('\n')
    bad = []
    with cf.ThreadPoolExecutor(jobs) as ex:
        for n, code, o, s in ex.map(one, names):
            ok = code == 0 and (write or ref.get(n) == o); print(f'{n}: exit {code}, {s:.0f} s, {"ok" if ok else "DIFFERENT" if code == 0 else "FAILED"}', flush=True)
            if not ok: bad.append(n)
            if write: ref[n] = o
    if write: open(REF, 'w').write(''.join(f'== {k}\n{ref[k]}\n' for k in RUNS if k in ref)); return 0
    if bad: print('CURVE RUNS FAILED:', *bad); return 1
    print(f'CURVE RUNS OK ({tier}): {len(names)} runs as in the reference')
sys.exit(main(sys.argv[1:]))
