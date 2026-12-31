"""Which built modules of RangeLIS/Curve can be imported together?  Two files sometimes declare the same name; then the later one is left out here and read in a second run.  python3 Checks/Curve/curve_modules.py MODULES... -> groups, one line each, in .lake/curve_groups"""
import subprocess, re, sys, os, glob
B = '.lake/build/lib/lean/'
ms = sorted('RangeLIS.Curve.' + os.path.basename(f)[:-5] for f in glob.glob('RangeLIS/Curve/*.lean'))
todo = [m for m in ms if m != 'RangeLIS.Curve.All' and os.path.exists(B + m.replace('.', '/') + '.olean')]
# the final form: only the modules that the theorems `curve` and, for lists, `curve_lists`, `curve_grow` import (tests and unfinished modules are not in it)
if os.path.exists(B + 'RangeLIS/Curve/WECurve.olean'):
    need = set(); go = ['RangeLIS.Curve.WECurve', 'RangeLIS.Curve.AGrowCurve']
    while go:
        m = go.pop()
        if m in need: continue
        need.add(m); go += [x for x in re.findall(r'^(?:public )?import (RangeLIS\.Curve\.\S+)', open(m.replace('.', '/') + '.lean').read(), re.M)]
    lost = sorted(need - set(todo))
    if lost: print('not built:', *lost); sys.exit(1)
    todo = sorted(need)
groups = []
while todo:
    out = []; cur = list(todo); why = []
    while cur:
        open('.lake/CurveImp.lean', 'w').write('\n'.join('import ' + m for m in cur) + '\n')
        r = subprocess.run(['lake', 'env', 'lean', '.lake/CurveImp.lean'], capture_output=True, text=True)
        s = r.stdout + r.stderr
        m = re.search(r'import (\S+) failed, (.*)', s)
        if r.returncode == 0: break
        if not m: print(s[:800]); sys.exit(1)
        bad = m[1]; why.append(m[0][:250])
        # leave out the module that fails and everything that imports it
        drop = {bad}; ch = True
        while ch:
            ch = False
            for x in cur:
                if x in drop: continue
                imps = re.findall(r'^import (\S+)', open(x.replace('.', '/') + '.lean').read(), re.M)
                if any(i in drop for i in imps): drop.add(x); ch = True
        out += [x for x in cur if x in drop]
        cur = [x for x in cur if x not in drop]
    groups.append(cur); print(len(cur), 'together;', *why, sep='\n  ')
    if len(out) == len(todo): print('no progress'); break
    # the second run: what was left out, alone
    todo = out
open('.lake/curve_groups', 'w').write('\n'.join(' '.join(g) for g in groups) + '\n')
