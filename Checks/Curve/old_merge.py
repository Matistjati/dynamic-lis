"""old_merge.py: the complaints of curve_old.lean against curve_old_known.txt, the planted programs, and what kept functions may name"""
import re,sys
known={tuple(l.split(' | ')[0].split()) for l in open('Checks/Curve/curve_old_known.txt')}
t=open('.lake/old.all').read(); t2=open('.lake/old.true').read(); m=open('.lake/old.mutants').read(); bad=[]
got={(a,b) for a,b in re.findall(r'^(AFTER|ALIAS|SHARED|PART|BESIDE|LOOP) (\S+?):',t+'\n'+t2,re.M)}
new=[l for l in sorted(set((t+'\n'+t2).splitlines())) if (x:=re.match(r'(AFTER|ALIAS|SHARED|PART|BESIDE|LOOP) (\S+?):',l)) and (x[1],x[2]) not in known]
if new: bad+=['NEW: '+l for l in new]
if any('FAILED ' in x or 'error' in x or 'OLDSTATE' not in x for x in (t,t2)): bad.append('the check itself failed')
r=len(re.findall('REFUSED',m)); f=len(re.findall('FINE',m))
if (r,f)!=(18,3) or 'error' in m: bad.append(f'planted programs: {r} refused, {f} honest accepted')
# functions that are kept over a write: which fields they must not name
no={'Ind.Tall.Flank.lend':'kids','Ind.Tall.Flank.scoreT':'kids','Ind.Tall.Layer.readA':'kids','Ind.Tall.Layer.readC':'kids','Low.Cross.lent':'fwd|bwd','Low.Cross.keptT':'fwd|bwd','Low.Cross.profileT':'fwd|bwd','Ind.Comp.GroupSt.kit':'gens|opens|logs','Quest.layerBirthT':'log','Quest.itemT':'log','Quest.weightsT':'log|cells','Quest.heightT':'log'}
reads=dict(re.findall(r'READS RangeLIS\.Curve\.(\S+): (.*)',t))
for n,p in no.items():
    if n not in reads: bad.append('no READS for '+n)
    elif re.search(r'\.('+p+r')\b',reads[n]): bad.append(f'{n} names {p}: {reads[n]}')
gone=known-got
# lists that are made without a step: every taker must be known (curve_takers.txt)
li=open('.lake/old.lists').read(); short=lambda x: x.strip().replace('RangeLIS.Curve.','')
takers={tuple(short(x) for x in l.split(' | ')[:2]) for l in open('Checks/Curve/curve_takers.txt') if not l.startswith('#')}
pairs={(short(m),short(t)):d for d,m,t in re.findall(r'^LIST (\S+) \| (\S+) \| (\S+)$',li,re.M) if not d.endswith('._f')}
new2={q:d for q,d in pairs.items() if q not in takers and not d.startswith('FreeLists.Planted') and not d.startswith('Planted')}
bad+=[f'NEW TAKER: {d}: the list {m} goes to {t}' for (m,t),d in new2.items()]
if 'error' in li or 'FREELISTS' not in li: bad.append('the check of the lists itself failed')
if ('Ind.TermKit.stand','Little.nthT') not in pairs or ('Ind.TermKit.stand','Little.nthT') in takers: bad.append('the planted taker of one layer was not refused')
if takers-set(pairs): print('takers known but gone:',*sorted(' -> '.join(g) for g in takers-set(pairs)),sep='\n  ')
print(f'{len(pairs)} pairs (list, taker), {len(new2)} new')
if gone: print('known but gone:',*sorted(' '.join(g) for g in gone),sep='\n  ')
d=re.search(r'OLDSTATE (.*)',t)
print(d and d[1],f'| {len(got)} pairs (kind, program), {len(new)} new | {r} planted refused, {f} honest accepted | {len(no)} kept functions name no array that is written, except the cells')
print('\n'.join(bad)); print('CURVE OLD STATE '+('FAILED' if bad else 'OK')); sys.exit(bool(bad))
