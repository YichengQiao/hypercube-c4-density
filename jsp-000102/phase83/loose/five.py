"""Cover all 5+8 prism pairs in one spectrum, with compulsory 38-joins."""
from prisms import *
sys.path.insert(0,str(root/'phase74/both'))
import roots
def build(d):
    s=roots.code().split("int main(")[0]
    s+=(root/'phase74/both/children.cpp').read_text().split("struct E{")[0].replace('cap==27','cap==26')
    s=s[:s.index('W require(G')] + s[s.index('pair<int,W> compute(A'):]
    s+=(here/'five.cpp').read_text()
    sp.run(['g++','-std=c++20','-march=native','-O3','-x','c++','-','-o',d/'solve'],input=s.encode(),check=True)
def payload(t,k):
    q=quota()[k][1:]; l=set(choices(t)); low=set();good=[]
    for h in specs(t):
        for r in set(it.permutations(h)):
            m=tuple(sorted(x-y for x,y in zip(q,r)))
            if m in l:low.add(m);good.append(sorted([*h,24+(t==102)]))
    high=[x[:6]for x in upper(t)if sorted(w.bit_count()for w in x[:6])in good]
    return ''.join(' '.join(map(str,r))+'\n'for r in [q,[len(low)],*sorted(low),[len(high)],*high]).encode()
def run(d,t,k,period):
    fn=d/(str(t)+'bank');assert cores.seal(fn)==json.loads((here/(fn.name+'.json')).read_bytes())['checked']['sha']
    s=cores.cpu();w=time.monotonic()
    path=d/f'n{t}-{k}-{period}'
    with path.open('wb')as f:
        z=sp.run([d/'solve',fn,str(period),str(24+(t==102))],input=payload(t,k),stdout=f,stderr=sp.PIPE,check=True)
    counts=list(map(int,z.stderr.split()));print(counts)
    assert path.stat().st_size==56*sum(counts[6:])
    a=dict(checked=dict(counts=counts,sha=cores.seal(path)),cpu_s=cores.cpu()-s,wall_s=time.monotonic()-w,peak=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print(a)
    ref=here/(path.name+'.json')
    if '--record'in sys.argv:ref.write_text(json.dumps(a,indent=2)+'\n')
    else:assert a['checked']==json.loads(ref.read_text())['checked']
if __name__=='__main__':
    d=Path(sys.argv[1])
    if sys.argv[2]=='prep':build(d)
    else:run(d,*map(int,sys.argv[2:5]))
