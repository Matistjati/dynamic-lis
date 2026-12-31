"""Joins the parts of the charge check and compares every line with the lists of read lines.
  python3 merge.py [--also PREFIX] RAW...          sections -> *.txt here; every line that is not in a list -> NEW.txt
  python3 merge.py [--also PREFIX] --planted N RAW     RAW has the output of `#lines` for N planted programs: each must have a line that is NEW (its own, or of a definition that it calls)
Lists beside this file: curve_known.txt (complaints: definition | part of the text | class | reason) and curve_read.txt (WRAPS, GROWS, PAIRS, CARRIES, GIVEN, NUMBER: exact lines).  --also P: P_known.txt and P_read.txt, too."""
import sys,re,collections,os
here=os.path.dirname(os.path.abspath(__file__)); a=sys.argv[1:]; also=planted=None
if a[0]=='--also': also=a[1]; a=a[2:]
if a[0]=='--planted': planted=int(a[1]); a=a[2:]
P=[os.path.join(here,'curve')]+([also] if also else [])
READ=('WRAPS','GROWS','PAIRS','CARRIES','GIVEN','NUMBER')
GIVEN=r'^takes a (function that is not counted|COUNTED function)( in [^:]*)?: '
def kind(why):
    if re.search(GIVEN,why): return 'GIVEN'
    k=why.split(' ')[0]; return k if k in READ+('COPIES',) else None
# --- the parts; one that crashed must not pass as one without complaints
sec=collections.defaultdict(set); bad=[]; owner={}; who=None
for f in a:
    cur=None; ended=False
    for l in open(f):
        if re.match(r'^\S+\.lean:\d+:\d+: error',l): bad.append(f'{f}: {l[:200].rstrip()}')
        l=l.rstrip('\n'); l=re.sub(r'^.*?info: ','',l)
        if l.startswith('PLANTED '): who=l[8:]; owner[who]=set(); continue
        if planted and who and re.match(r'^\S+ \S+: ',l): owner[who].add(l)
        if l=='END': who=None
        m=re.match(r'^(PROGRAMS|HELPERS|FIELDS|LATER|COMPLAINTS|END|ABSENT)\b',l)
        if m: cur=m[1]; ended|=cur=='END'; last=None
        elif cur=='COMPLAINTS' and l.strip() and last and not re.match(r'^\S+ \S+: ',l): sec[cur].discard(last); last+=' '+l.strip(); sec[cur].add(last)   # a type over several lines
        elif cur and l.strip(): sec[cur].add(l); last=l
    if not ended: bad.append(f'{f}: did not come to its end')
if bad: print('A PART OF THE CHECK CRASHED',*bad[:8],sep='\n'); sys.exit(1)
def put(n,ls):
    if not planted: open(n+'.txt','w').write('\n'.join(sorted(ls))+('\n' if ls else ''))
for k in sec: put(k,sec[k]); planted or print(k,len(sec[k]))
def parts(l):
    m=re.match(r'^\S+ (\S+): (.*)$',l); return m[1],m[2]
C=sec['COMPLAINTS']; by=collections.defaultdict(set)
for l in C: by[kind(parts(l)[1])].add(l)
for k in READ+('COPIES',): put(k,by[k]); planted or print(k,len(by[k]))
rest=by[None]
# lists by class only; what each means is in curve_charges.md.  OPAQUE (short proof only): the state of a child whose type depends on its kind or height, and records whose fields are programs: they are read where they are made
cls=[('HOLDS',r'(is used for|returns|gives|carries|stores|operations on) (a |operations on a )?(PLAIN|COUNTED) function|is used for RangeLIS.Steps|returns operations on|stores a type that is an argument'),('CLASS',r'instance of Decidable|is used for Decidable')]
if also: cls.insert(0,('OPAQUE',r'a type that does not reduce|Sigma|(takes|returns|gives|carries|stores) RangeLIS\.Steps in|takes a COUNTED function in'))
for n,pat in cls: w={l for l in rest if re.search(pat,l)}; rest=rest-w; put(n,w); planted or print(n,len(w))
put('COMPLAINTS',rest)
# --- the lists of read lines
known=[]; read=set(); own=set()
for q in P:
    for x in open(q+'_known.txt'):
        if x.strip() and x[0]!='#': known.append([y.strip() for y in x.split('|')]+[q])
    for x in open(q+'_read.txt'):
        if x[0]=='#' or not x.strip(): continue
        code,d,k,items=[y.strip() for y in x.rstrip('\n').split(' | ',3)]
        for i in items.split(' ;; '):
            read.add((d,k,i.strip()))
            if q==P[-1]: own.add((d,k,i.strip()))
new=[]; seen=set(); used=set(); n=collections.Counter()
for k in READ:
    for l in sorted(by[k]):
        d,why=parts(l); t=why if k=='GIVEN' else why[len(k)+1:]
        if (d,k,t) in read: seen.add((d,k,t)); n[k]+=1
        else: new.append(l)
for l in sorted(rest):
    d,why=parts(l); d=d.replace('RangeLIS.Curve.','').replace('RangeLIS.Short.','Short.')
    i=next((i for i,x in enumerate(known) if x[0]==d and x[1] in why),None)
    if i is None: new.append(l)
    else: used.add(i); n[known[i][2]]+=1
if planted:
    miss=[x for x,ls in owner.items() if not ls & set(new)]
    print('planted programs with a NEW line:',len(owner)-len(miss),'of',planted,*miss); sys.exit(1 if miss or len(owner)!=planted else 0)
put('NEW',new)
print('read or known', dict(n), '; NEW', len(new)); print(*new[:40],sep='\n')
for i,x in enumerate(known):
    if i not in used and x[-1]==P[-1]: print('no longer a complaint:',x[0],x[1])
for x in sorted(own-seen): print('no longer there:',*x)
g=collections.defaultdict(list)
for l in rest: d,why=parts(l); g[why].append(d)
with open('GROUPS.txt','w') as o:
    for w,x in sorted(g.items(),key=lambda x:-len(x[1])): o.write(f'{len(x):4} {w}   ::  {"; ".join(sorted(x)[:4])}\n')
