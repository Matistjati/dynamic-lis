"""scripts/fingerprint.py FILE: the fingerprint of an exported RAM program, the function `V` of Checks/ProgramPrint.lean"""
import sys
P=2**127-1; X=71828182845904523536028747135266249775
K={'c':1,'m':2,'+':3,'-':4,'*':5,'/':6,'l':7,'s':8,'j':9,'<':10,'=':11,'h':12}
h=0
for l in open(sys.argv[1]):
    f=l.split(); o=f[0]; g=list(map(int,f[1:])); r=[0,0,0]; n=0
    if o in 'cj<=': n=g.pop()
    r[:len(g)]=g; assert max(r)<32
    h=(h*X+K[o]+16*(r[0]+32*(r[1]+32*r[2]))+2**19*n)%P
print(h)
