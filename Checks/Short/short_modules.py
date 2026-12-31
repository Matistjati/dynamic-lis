"""Which built modules of RangeLIS/Short can be imported together -> .lake/short_groups (one line for each group).  Modules whose .olean is missing are printed: the check does not see them."""
import glob, os, re, subprocess, sys
B = '.lake/build/lib/lean/'
skip = re.compile(r'\.All$')   # tests stand in Tests
ms = sorted('RangeLIS.Short.' + os.path.basename(f)[:-5] for f in glob.glob('RangeLIS/Short/*.lean'))
ms = [m for m in ms if not skip.search(m)]
def ok(m):
    o = B + m.replace('.', '/') + '.olean'; return os.path.exists(o)
todo = [m for m in ms if ok(m)]
print('not built:', *[m[15:] for m in ms if not ok(m)])
imp = {m: re.findall(r'^import (\S+)', open(m.replace('.', '/') + '.lean').read(), re.M) for m in todo}
groups = []
while todo:
    cur = list(todo)
    while cur:
        open('.lake/ShortImp.lean', 'w').write('\n'.join('import ' + m for m in cur) + '\n')
        r = subprocess.run(['lake', 'env', 'lean', '.lake/ShortImp.lean'], capture_output=True, text=True); s = r.stdout + r.stderr
        if r.returncode == 0: break
        m = re.search(r'import (\S+) failed, (.*)', s) or re.search(r"object file '[^']*/(RangeLIS/Short/\w+)\.olean'", s)
        if not m: print(s[:800]); sys.exit(1)
        bad = m[1].replace('/', '.'); print('left out:', m[0][:200])
        drop = {bad}; n = 0
        while n != len(drop):
            n = len(drop); drop |= {x for x in cur if any(i in drop for i in imp[x])}
        cur = [x for x in cur if x not in drop]
    if not cur: break
    groups.append(cur); todo = [x for x in todo if x not in cur]
open('.lake/short_groups', 'w').write('\n'.join(' '.join(g) for g in groups) + '\n')
print([len(g) for g in groups])
