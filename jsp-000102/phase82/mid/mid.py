from seeds import *
from geometry import generates as old
from functools import cache
from itertools import combinations,permutations
@cache
def generates(s,R):
    if s<6:return old(s,R)
    assert s==6 and R<=30
    # At least six induced edges force connectivity and a cycle.
    # A spanning tree containing all but one cycle edge repeats an axis.
    out=[]
    rest={tuple([0,*c]) for c in combinations(range(1,16),5)
          if 42-2*sum((x^y).bit_count()==1 for x,y in combinations((0,*c),2))==R}
    while rest:
        w=min(rest)
        out.append(w)
        for root in w:
            for p in permutations(range(4)):
                rest.discard(tuple(sorted(sum(1<<j for j,i in enumerate(p) if (x^root)>>i&1) for x in w)))
    return out
import json,gzip,tempfile
from collections import Counter
def compile(t):
    src=(P/'inverse.cpp').read_text().replace('const int threshold=thirteen?17:19;', 'const int threshold=17;').replace('T.size()==19','T.size()>=17').replace('assert(thirteen || repair.size()<=25);','')
    mark='        auto anchor=make_anchors'
    src=src.replace(mark,Path(__file__).with_name('subset.inc').read_text()+mark)
    (t/'join.cpp').write_text(src)
    subprocess.run(['g++','-I',str(P),'-O3','-std=c++20','-mpopcnt',t/'join.cpp','-o',t/'join'],check=True)

def one(t,key):
    v,a,b,k=key;ts=groups(17)
    def file(d,n):return t/f's{d}_{n}'
    W=[r for r in ts if tuple(r[:4])==key and file(a,k).stat().st_size and file(b,r[4]).stat().st_size]
    if not W:return []
    seeds=[[f,n,*map(int,w.split())] for f,n in sorted({(a,k),*((b,r[4]) for r in W)}) for w in file(f,n).read_text().splitlines()]
    boxes=[r[:6]+list(shore) for r in W for per in r[6] for shore in (generates(r[5],per) if r[5] else [()])]
    buf=''.join(' '.join(map(str,x))+'\n' for x in [[len(seeds)],*seeds,*boxes])
    ret=subprocess.run([t/'join',str(v),str(a),str(b),'thirteen' if v==13 else 'all'],input=buf,text=True,capture_output=True,timeout=120)
    assert not ret.returncode,ret.stderr
    trace=[]
    for line in ret.stdout.splitlines():
        name,*val=line.split()
        trace.append([name,*map(int,val)])
    return trace
def trial(t,vs,skip=True):
    for v in vs:
        for key in sorted({tuple(r[:4]) for r in groups(17) if r[0]==v}):
            f=t/('_'.join(map(str,key))+'.gz')
            if skip and f.exists():continue
            trace=one(t,key)
            f.write_bytes(gzip.compress(json.dumps(trace).encode(),mtime=0))
            print(key,*(r for r in trace if r[0]=='total'),flush=True)
if __name__=='__main__':
    t=Path('/tmp/mid82')
    if not (t/'join').exists():compile(t)
    trial(t,list(map(int,sys.argv[1:])))
