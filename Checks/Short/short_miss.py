# The sharp verdict on the wrong answers of Tests/Short/MissMain.lean.  Called by short_runs.py:   python3 -I Checks/Short/short_miss.py OUT ERR [detail]
# Independent check of one run of the native program (stdout in OUT, stderr in ERR).  Shares no code with the Lean tests.
# Every answer is compared with the longest chain; for a pair in a high rectangle that is in use, the layers printed at the birth are
# compared with their definition (points of rank 1 + chi mod Lambda of the span at the birth, empty if more than M m/Lambda), and with the hits.
import sys,collections
from bisect import bisect_left
def chain(P,a,x,b,z):              # longest chain in slots (a,b], heights (x,z]; P sorted by slots
    t=[]
    for s,h in P:
        if a<s<=b and x<h<=z:
            i=bisect_left(t,h); t[i:i+1]=[h]
    return len(t)
def slow(P,a,x,b,z):               # the same by the quadratic recursion
    Q=[p for p in P if a<p[0]<=b and x<p[1]<=z]; L=[]
    for i,p in enumerate(Q): L.append(1+max([L[j] for j in range(i) if Q[j][0]<p[0] and Q[j][1]<p[1]],default=0))
    return max(L,default=0)
def pts(s): return [tuple(map(int,q.split(','))) for q in s.split(';') if q]
def drawn(P0,n,box,M,chi):
    X0,X1,C0,C1=box; Z=[p for p in P0 if X0<p[1]<=C1]; rk=[]
    for i,p in enumerate(Z): rk.append(1+max([rk[j] for j in range(i) if Z[j][1]<p[1]],default=0))
    H=max(rk,default=0)
    if H==0: return 0,[[] for _ in chi]
    out=[]
    for w in chi:
        A=sorted((p for p,r in zip(Z,rk) if r==1+w%H),key=lambda p:p[1]); out.append(A if len(A)*H<=M*len(Z) else [])
    return H,out
def bin_(M,V,v):                   # the bins of lem:cells: M equal ones below V, then M in each [2^h V, 2^(h+1) V)
    if v<V: return v*M//V
    h=(v//V).bit_length()-1; return M*(h+1)+(v-2**h*V)*M//(2**h*V)
def boxes(P0,n,d,mid,e,M,V):       # rectangles by definition: pairs of bins, without those with both scores below V, which form one low rectangle
    lo={}; hi={}; low=[]
    for x in range(d,mid): lo.setdefault(bin_(M,V,chain(P0,0,x,n,mid)),[]).append(x)
    for z in range(mid,e+1): hi.setdefault(bin_(M,V,chain(P0,0,mid,n,z)),[]).append(z)
    S={(min(a),max(a),min(b),max(b)) for i,a in lo.items() for k,b in hi.items() if i>=M or k>=M}
    a=[x for i,l in lo.items() if i<M for x in l]; b=[z for k,l in hi.items() if k<M for z in l]
    return S,(min(a),max(a),min(b),max(b)) if a and b else None
def runs(f):
    r=None
    for l in open(f,errors='replace'):
        k=l[0]
        if k=='N':
            r=dict(Z=[],V=[],A=[],R=None); a,b=l[2:].split('|'); r['N']=list(map(int,a.split())); r['chi']=eval(b); yield r
        elif r is None: continue
        elif k=='Z': r['Z']=pts(l[2:].strip())
        elif k=='V': r['V'].append(tuple(map(int,l[2:].split())))
        elif k=='A': r['A'].append(tuple(map(int,l[2:].split())))
        elif k=='R': r['R']=l.strip()
def births(f):
    L=[]
    for l in open(f,errors='replace'):
        if l.startswith('RUN'): L.append([]); ep=0
        elif l.startswith('P '): ep+=1
        elif l.startswith('B ') and L:
            h,*cs=l[2:].rstrip('\n').split(' | '); D0,d,mid,e,x=map(int,h.split()); C=[]
            for c in cs:
                q=c.split(' ',5); C.append((tuple(map(int,q[:4])),None if q[4]=='ord' else [pts(y) for y in (q[5] if len(q)>5 else '').split('/')]))
            L[-1].append((D0,d,mid,e,x,C,ep))
    return L
out,err=sys.argv[1:3]; detail=len(sys.argv)>3
T=collections.Counter(); B=births(err)
for r,bs in zip(list(runs(out)),B):
    n,E,M,V,u,seed,samp,hand=r['N']
    if r['R'] is None: T['unfinished']+=1
    hist=[sorted(r['Z'])]
    for ins,s,h in r['V']:
        P=[p for p in hist[-1] if p!=(s,h)]; hist.append(sorted(P+[(s,h)]) if ins else P)
    seen={}
    for D0,d,mid,e,size,C,_ in bs:
        if D0<len(hist):
            S,w=boxes(hist[D0],n,d,mid,e,M,M*V*size); T['crossings born']+=1
            if S!={c[0] for c in C if c[1] is not None} or [c[0] for c in C if c[1] is None]!=([w] if w else []): T['RECTANGLES NOT AS DEFINED']+=1
    for D,x,z,v in r['A']:
        P=hist[D]; t=chain(P,0,x,n,z); T['answers']+=1; wrong=v!=t; T['wrong']+=wrong
        if wrong and slow(P,0,x,n,z)!=t: T['CHECKER BROKEN']+=1
        start=(D-1)//E*E
        cand=[b for b in bs if b[6]==(D-1)//E and b[0]<=D and b[1]<=x<b[2]<=z<=b[3]]
        why=None
        if cand:
            m=max(cand,key=lambda b:b[0]); D0,d,mid,e,size,C,_=m
            own=sum(d<h<=e for _,_,h in r['V'][D0:D])
            if own<u*size:
                cell=[c for c in C if c[0][0]<=x<=c[0][1] and c[0][2]<=z<=c[0][3]]
                if len(cell)!=1: T['CELLS WRONG']+=1; why='cells'
                elif cell[0][1] is not None:
                    box,ls=cell[0]; T['high']+=1; key=(D0,box)
                    if key not in seen:
                        H,want=drawn(hist[D0],n,box,M,r['chi']); seen[key]=(H,hand or want==ls)
                        T['high rectangles']+=1; T['LAYERS NOT AS DRAWN']+=not seen[key][1]
                    off=[max([chain(P,0,x,p[0],p[1])+chain(P,p[0],p[1],n,z) for p in ps if x<=p[1]<=z],default=None) for ps in ls]
                    miss=sum(o!=t for o in off); T['layer x pair']+=len(ls); T['layer misses']+=miss
                    best=max([o for o in off if o is not None],default=0)
                    if any(o is not None and o>t for o in off): T['OFFER TOO LARGE']+=1
                    if miss==len(ls):
                        H,ok=seen[key]; T0=chain(hist[D0],0,x,n,z); life=M*sum(box[0]<h<=box[3] for _,_,h in r['V'][D0:D])<=H; loss=M*H<=M*T0+2*H
                        T['all layers miss, score 0' if t==0 else 'all layers miss']+=1; T['  … and the answer is right']+=not wrong
                        if t: T['  … life longer than Lambda/M']+=not life
                        why='MISS' if ok and v==best else 'FAULT (layers)' if not ok else 'FAULT (answer is not the best offer)'
                        if detail and wrong:
                            bad=[k for k in range(1,H+1) if not any(x<=p[1]<=z and chain(P,0,x,*p)+chain(P,*p,n,z)==t for p in drawn(hist[D0],n,box,M,[k-1])[1][0])]
                            print(f'n {n} seed {seed} sample {samp} date {D} pair ({x},{z}): answer {v}, true {t}; crossing born at {D0} size {size}, events since {own}; rectangle {box}, Lambda {H}, T0 {T0}; ranks {[1+w%H for w in r["chi"]]}, bad ranks now {bad}; offers {off}; layers {ls}; life<=Lambda/M {life}, (22) {loss}; {why}')
                    elif wrong: why='FAULT (a layer hits)'
                else: why='FAULT (low)' if wrong else None
            else: why='FAULT (suspended)' if wrong else None
        else: why='FAULT (no crossing)' if wrong else None
        if wrong: T['wrong: '+str(why)]+=1
        if wrong and detail and why!='MISS': print('n',n,'seed',seed,'sample',samp,'date',D,'pair',(x,z),v,t,why)
for l in open(out,errors='replace'):
    if l[0]=='W': T['old verdict '+l.split(', ')[2].split()[0]]+=1
for l in open(err,errors='replace'):
    if l[0] in 'JE': T[' '.join(l.split()[:4 if l[0]=='E' else 2])]+=1
    elif l[0]=='H': T['level '+' '.join(l.split()[1:])]+=1
print('; '.join(f'{k} {v}' for k,v in T.items() if v))
