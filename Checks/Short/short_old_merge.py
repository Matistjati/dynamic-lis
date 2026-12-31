"""short_old_merge.py GROUPS: the complaints against curve_old_known.txt and short_old_known.txt (KIND definition | reason), and the planted programs"""
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__)); G = int(sys.argv[1]); bad = []
def known(p): return {tuple(l.split(' | ')[0].split()) for l in open(p) if ' | ' in l} if os.path.exists(p) else set()
K, C = known(here + '/short_old_known.txt'), known('Checks/Curve/curve_old_known.txt')
t = ''
for g in range(G):
    s = open(f'.lake/sold.g{g}').read(); t += s
    print(f'group {g}:', *re.findall(r'OLDSTATE .*|OLDREAL .*', s))
    if 'error' in s or 'FAILED ' in s or 'OLDSTATE' not in s: bad.append(f'the check failed in group {g}: ' + ' / '.join(re.findall(r'.*(?:error|FAILED ).*', s)[:3])[:600])
hits = sorted({l.removeprefix('R') for l in t.splitlines() if re.match(r'R?(AFTER|ALIAS|SHARED|PART|BESIDE|LOOP) \S+?:', l)})
key = lambda l: tuple(re.match(r'(\w+) (\S+?):', l).groups())
got = {key(l) for l in hits}; new = [l for l in hits if key(l) not in K | C]
open('.lake/sold.new', 'w').write('\n'.join(new) + '\n')
real = sorted(set(re.findall(r'^(?:REAL|SEEN|CHAIN|NAMES|RAFTER|RALIAS|RSHARED|RPART|RBESIDE|RLOOP) .*', t, re.M))); open('.lake/sold.real', 'w').write('\n'.join(real) + '\n')
m = open('.lake/sold.M').read(); r, f = len(re.findall('REFUSED', m)), len(re.findall('FINE', m))
if (r, f) != (17, 4) or 'error' in m: bad.append(f'planted programs: {r} refused, {f} honest accepted ' + ' / '.join(re.findall(r'.*error.*', m))[:900])
print(f'{len(got)} pairs (kind, program): {len(got & C)} known from the long proof, {len(got & K)} from short_old_known.txt, {len({key(l) for l in new})} new; planted: {r} refused, {f} accepted')
gone = K - got
if gone: print('known but gone:', *sorted(' '.join(g) for g in gone), sep='\n  ')
bad += ['NEW ' + l for l in new]
print('\n'.join(bad)); print('SHORT OLD STATES ' + ('FAILED' if bad else 'OK')); sys.exit(bool(bad))
