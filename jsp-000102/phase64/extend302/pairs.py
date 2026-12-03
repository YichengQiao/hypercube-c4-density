"""All 20 fixed 302 layers against labelled 296 partners and every compatible relative isometry."""
from pathlib import Path
from itertools import permutations,islice
import hashlib,json,sys,subprocess,tempfile,time,resource
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'layers'))
from physical import as_bank,describe,glue,relocate
quota=[43,43,43,39,39,39,50]
def save(n,g):
    (D/n).write_bytes(''.join(f'{x} {y}\n' for x,y in sorted(g)).encode())
def load(n):return {tuple(map(int,s.split())) for s in (D/n).read_bytes().splitlines()}
def sources():
    f=D.parent/'census/facet302.json';left=[]
    for row in json.loads(f.read_bytes())['classes']:
        g={(x,x+(1<<d)) for d,w in enumerate(row[:7]) for x in range(128)
           if not x>>d&1 and w>>((x&((1<<d)-1))|((x>>(d+1))<<d))&1}
        s=describe(g,7);assert s['edges']==302 and s['directions']==[42]*3+[46]*3+[38] and s['squares'][4]==0;left.append(g)
    assert len(left)==20
    mothers=[];right=[]
    for l in (D/'mothers.txt').read_bytes().splitlines():
        lo,hi,*spec=map(int,l.split());s=lo|(hi<<64)
        g={(x,x+(1<<d)) for d in range(7) for x in range(128) if not x>>d&1 and
           (((x&((1<<d)-1)).bit_count()^(s>>x)^(s>>(x+(1<<d)))))&1}
        info=describe(g,7);assert info['directions']==spec==[43]*3+[39]*3+[51] and sum(info['squares'][::2])==0;mothers.append(g)
        right.extend(g-{e} for e in sorted(g) if e[1]-e[0]==64)
    assert len(right)==663 and len({frozenset(g) for g in right})==663
    return left,mothers,right

def compile(path,t):subprocess.run(['g++','-O3','-march=native','-std=c++20',path,'-o',t],check=True)
def bankrow(w):return ' '.join(map(str,w))
def main(record):
    st=time.monotonic();c0=time.process_time();L,parents,R=sources()
    tables=[];best=None
    with tempfile.TemporaryDirectory() as td:
        t=Path(td);compile(D.parent/'layers/relative.cpp',t/'scan')
        right='X 663\n'+''.join('0 0 '+bankrow(as_bank(g))+'\n' for g in R)
        for i,fg in enumerate(L):
            raw=('X 1\n0 0 '+bankrow(as_bank(fg))+'\n'+right).encode()
            name,n,ch,c,m,k,a,b,pi,tr,h,rev=subprocess.check_output([t/'scan'],input=raw).split()
            total,mm,ties,a,b,pi,tr,h,rev=map(int,(c,m,k,a,b,pi,tr,h,rev));assert int(n)==302 and int(ch)==0 and rev==1 and b==0 and h==6 and total==663*36*128
            perm=next(islice(permutations(range(7)),pi,None));F=relocate(fg,perm,tr);G,match=glue(F,R[a]);stat=describe(G,8)
            assert match==mm and stat['squares'][4]==0 and stat['directions'][:7]==[85]*6+[88]
            tables.append(dict(fixed=i,matching=mm,ties=ties,positions=total,partner=a,permutation=perm,translation=tr,cube=stat))
            if best is None or mm<best[0]:best=(mm,F,R[a],G)
    mm,F,B,G=best
    for name,g in [('fixed302.edges',F),('partner296.edges',B),('joined.edges',G)]:
        if record:save(name,g)
        assert load(name)==g
    out=json.loads(json.dumps(dict(upstream=hashlib.sha256((D.parent/'census/facet302.json').read_bytes()).hexdigest(),rows=tables,
               parents=len(parents),partners=len(R),minimum=mm,graph=describe(G,8))))
    ch=resource.getrusage(resource.RUSAGE_CHILDREN);cost=dict(cpu_seconds=round(time.process_time()-c0+ch.ru_utime+ch.ru_stime,3),
                         wall_seconds=round(time.monotonic()-st,3),peak_kib=max(ch.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    f=D/'pairs.json'
    if record:f.write_text(json.dumps(dict(checked=out,cost=cost),indent=1)+'\n')
    else:assert out==json.loads(f.read_bytes())['checked']
    print(mm,[r['matching'] for r in tables],cost)
if __name__=='__main__':main('--record' in sys.argv)
