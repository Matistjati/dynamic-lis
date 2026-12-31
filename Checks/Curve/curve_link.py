"""curve_link.py MODULE OUT [JOBS]: a native program from the .c files of Lake, only from the modules whose code it uses (the whole of Mathlib would be too much); the others get an empty initializer.
in the root of the project, after `lake build MODULE:c`."""
import sys,os,re,subprocess,glob
from concurrent.futures import ThreadPoolExecutor,ProcessPoolExecutor
mod,out=sys.argv[1:3]; J=int(sys.argv[3]) if len(sys.argv)>3 else 6; T=os.path.dirname(os.path.dirname(subprocess.run(['lake','env','which','lean'],capture_output=True,text=True).stdout.strip()))
R=os.getcwd(); O=R+'/.lake/curve_link'; os.makedirs(O,exist_ok=True)
roots=[R+'/.lake/build/ir']+[os.path.realpath(p)+'/.lake/build/ir' for p in glob.glob(R+'/.lake/packages/*')]
files=[]
for r in roots:
    for d,_,fs in os.walk(r): files+=[d+'/'+f for f in fs if f.endswith('.c') and not f.startswith('Challenge')]
rx=re.compile(r'^(?:LEAN_EXPORT |static )?[\w\* ]*?\b(\w+)(?:\(.*\)\{|;| = .*)$')
ix={}
def scan(f):
    L=[]
    for l in open(f,errors='replace'):
        if l.startswith('LEAN_EXPORT'): L.append(re.split(r'[(;=\[]',l,maxsplit=1)[0].split()[-1].lstrip('*'))
    return f,set(L)
with ProcessPoolExecutor(J) as p:
    for f,L in p.map(scan,files,chunksize=50):
        for s in L: ix.setdefault(s,f)
def comp(f):
    o=O+'/'+f.replace('/','_')[-180:]+'.o'
    if not os.path.exists(o) or os.path.getmtime(o)<os.path.getmtime(f):
        r=subprocess.run([T+'/bin/leanc','-c','-O2','-o',o,f],capture_output=True,text=True)
        if r.returncode: print(f,r.stderr[:500]); sys.exit(1)
    u=subprocess.run(['nm','-u',o],capture_output=True,text=True).stdout.split()
    return o,[s for s in u if s!='U']
start=R+'/.lake/build/ir/'+mod.replace('.','/')+'.c'
todo=[start]; done={}; inits=set()
with ThreadPoolExecutor(J) as p:
    while todo:
        new=set()
        for f,(o,u) in zip(todo,p.map(comp,todo)):
            done[f]=o
            for s in u:
                if 'initialize_' in s: inits.add(s)
                elif s in ix: new.add(ix[s])
        todo=[f for f in new if f not in done]
    own={s for s,f in ix.items() if f in done}
deps={}; todo=[s for s in inits if s in ix and s not in own]
while todo:
    s=todo.pop()
    if s in deps: continue
    t=open(ix[s],errors='replace').read(); t=t[re.search(r'\b'+s+r'\(uint8_t builtin\) ?\{',t).start():]; t=t[:t.index('\n}')]
    deps[s]=[d for d in re.findall(r'res = (\w*initialize_\w+)\(builtin\)',t) if d in ix or re.match(r'(runtime_|meta_)?initialize_(Init|Std)',d)]
    todo+=[d for d in deps[s] if d in ix and d not in own and d not in deps]
lib=list(deps)
with open(O+'/stub.c','w') as g:
    g.write('#include <lean/lean.h>\n')
    for s in set(lib)|{d for v in deps.values() for d in v}: g.write(f'lean_object* {s}(uint8_t b);\n')
    for s in lib: g.write(f'lean_object* {s}(uint8_t b){{static bool g=false; if(g) return lean_io_result_mk_ok(lean_box(0)); g=true; lean_object* r;'+''.join(f'r={d}(b); if(lean_io_result_is_error(r)) return r; lean_dec_ref(r);' for d in deps[s])+'return lean_io_result_mk_ok(lean_box(0));}\n')
r=subprocess.run([T+'/bin/leanc','-o',out,O+'/stub.c']+list(done.values()),capture_output=True,text=True)
if r.returncode: print(r.stderr[-1500:]); sys.exit(1)
