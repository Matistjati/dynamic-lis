"""paper_old_merge.py: the complaints in .lake/pold.all and .lake/pold.real against paper_old_known.txt (KIND definition | reason), the planted programs, and the programs that were not read"""
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__)); bad = []; KIND = r'(AFTER|ALIAS|SHARED|PART|BESIDE|LOOP) (\S+?):'
rows = [l.rstrip('\n').split(' | ', 1) for l in open(here + '/paper_old_known.txt') if ' | ' in l and re.match('[A-Z]+ (DynLIS|RangeLIS)', l)]
K = {tuple(r[0].split()) for r in rows}
if len(K) != len(rows) or any(len(r[1]) < 20 for r in rows): bad.append('paper_old_known.txt: a line twice, or without a reason')
hits, read, num = set(), None, {}
for m in ('all', 'real'):
    s = open(f'.lake/pold.{m}').read(); hits |= {l for l in s.splitlines() if re.match(KIND, l)}
    n = re.search(r'OLDSTATE (\d+) theorems, (\d+) definitions in them, (\d+) read, (\d+) write, (\d+) complaints', s)
    if not n or 'error' in re.sub(r'(?m)^(ROOT|READ|WRITER) .*$', '', s) or 'FAILED ' in s: bad.append(f'the check failed ({m}): ' + s[-600:]); continue
    print(f'{m}:', n.group()); num[m] = n.groups(); r = set(re.findall(r'(?m)^READ (\S+)$', s))
    if read is not None and r != read: bad.append('the two runs did not read the same programs')
    read = r
key = lambda l: re.match(KIND, l).groups()
got = {key(l) for l in hits}; new = sorted(l for l in hits if key(l) not in K)
m = open('.lake/pold.M').read(); r, f = len(re.findall('^REFUSED', m, re.M)), len(re.findall('^FINE', m, re.M))
if (r, f) != (20, 4) or 'error' in m: bad.append(f'planted programs: {r} refused, {f} honest accepted ' + ' / '.join(re.findall(r'.*error.*', m))[:900])
# the programs of check_paper_charges.sh that no theorem of paper 1 reaches; each has to be of one of these kinds
P = 'RangeLIS.PaperText.'
OUT = [(r'Below\.|Legs\.(high|low)R$', 'below the square root: the other paper'),
       (r'XGap\.(listTrade|growTrade|bitsT|botV|innerV|ofService|twiceS)$', 'the lists below the square root: the other paper'),
       (r'XGap\.(idle|corV|listLine)$', 'only inside of proofs'), (r'Sweep\.into$', 'a part of `ins`, named for its proof'), (r'Cube\.Gap\.runL$', 'a run, only inside of proofs'),
       (r'B\.Struct\.|Cube\.(Builder|RowBuilder|Planner|ScoreBuild|Dict|Scores)\.|XGap\.Dyn\.', 'fields of a record; the programs in them are read'),
       (r'Cube\.Filled\.', '`Cube.Whole.X` with the parts filled in, equal by rfl; X and the parts are read')]
progs = []
for l in open('Checks/Paper/paper_charges.ref').read().splitlines()[1:]:
    if not re.fullmatch(r'[\w.\'₀-₉]+', l) or '.' not in l: break
    progs.append(l)
total = int(re.match(r'PROGRAMS (\d+)', open('Checks/Paper/paper_charges.ref').readline()).group(1))
if len(progs) != total: bad.append(f'Checks/Paper/paper_charges.ref: {len(progs)} of {total} programs found')
miss = [p for p in progs if p not in (read or ())]
bad += ['NOT READ ' + p for p in miss if not any(re.match(re.escape(P) + '(' + o + ')', p) for o, _ in OUT)]
gone = K - got
if gone: print('known but gone:', *sorted(' '.join(g) for g in gone), sep='\n  ')
bad += ['NEW ' + l for l in new]
if bad: print('\n'.join(bad)); print('PAPER OLD STATES FAILED'); sys.exit(1)
print(f'of the {total} programs of paper-charges {total - len(miss)} are read here; the others belong to the other paper, to proofs, or are fields and filled copies')
print(f"PAPER OLD STATES OK: {num['all'][2]} definitions behind {num['all'][0]} theorems, {len(got)} pairs (kind, program), all with a reason; {r} planted programs refused, {f} honest ones accepted")
