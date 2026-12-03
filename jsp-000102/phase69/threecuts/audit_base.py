"""Rebuild the scalar cases by distributing deficits on each pair of adjoining cells."""
import collections, gzip,hashlib,itertools,json,functools,resource,subprocess,sys,tempfile,time
from pathlib import Path
D=Path(__file__).resolve().parent;J=D.parents[1]
def read(f):return json.loads(gzip.decompress(f.read_bytes()))
def cpu():
    c=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+c.ru_utime+c.ru_stime
def banks():
    with tempfile.TemporaryDirectory() as td:
        prog=Path(td)/'audit'
        subprocess.run(['g++','-std=c++20','-O3',D/'physical_banks.cpp','-o',prog],check=True)
        inputrows=[]
        for n in [131,132]:
            inputrows.extend(' '.join(map(str,r[:6])) for r in read(J/f'phase64/census/atlas{n}.json.gz')['graphs'])
        text=subprocess.check_output([prog],input='\n'.join(inputrows).encode())
    side={132:set(),131:set()};pairs=collections.defaultdict(set)
    for line in text.splitlines():
        k,*w=line.split();w=tuple(map(int,w))
        if k==b'N':side[sum(w)].add(w)
        else:pairs[w[:5]].add(w[5:])
    return side,pairs
@functools.cache
def deficit(s,n):
    return [tuple(t.count(i) for i in range(n)) for t in itertools.combinations_with_replacement(range(n),s)]
bits=[1,2,4];starts={b:list(x for x in range(8) if x&b==0) for b in bits}
def raw_boards(neg,bank):
    @functools.cache
    def additive(target):
        return any(tuple(v-u for u,v in zip(x,target)) in neg[sum(target)-132] for x in neg[132])
    for u,v,w in itertools.combinations_with_replacement((4,5),3):
        for t in range(6):
            k={7:t,3:u-t,5:v-t,6:w-t}
            for b in bits:k[b]=12-sum(n for q,n in k.items() if b&q)
            k[0]=40-sum(k.values())
            if min(k.values())<0 or max(k.values())>16:continue
            ordered=[k[x] for x in range(8)]
            prices=[min(48,40+2*(n//2),32+4*n) for n in ordered]
            if sum(prices)<340:continue
            for deficitCell in deficit(sum(prices)-340,8):
                e=[x-y for x,y in zip(prices,deficitCell)]
                caps={4:100,5:101,7:107,8:108,20:112,21:112}
                options=[]
                for b in bits:
                    aa=[caps[k[x]+k[x+b]] for x in starts[b]]
                    cons=[]
                    for loss in deficit(sum(aa)-425,4):
                        cut={}
                        for x,a,d in zip(starts[b],aa,loss):
                            y=x+b;h=k[x]+k[y];s=a-d;c=s-e[x]-e[y]
                            if not 0<=c<=min(32,16+h):break
                            if s==112 and c%2:break
                            if s+32-h>=131 and h in (7,8) and (k[x],k[y],e[x],e[y],c) not in bank:break
                            cut[x]=c
                        else:cons.append(cut)
                    if not cons:break
                    options.append(cons)
                if len(options)<3:continue
                for arr in itertools.product(*options):
                    pairs=dict(zip(bits,arr))
                    for b in bits:
                        i,j=[d for d in bits if d!=b];x=pairs[i];y=pairs[j]
                        q=(e[0],e[i],e[j],e[i+j],x[0],x[j],y[0],y[i])
                        total=sum(q)
                        if total not in (263,264):break
                        if not max(302-total,39 if k[i+b]+k[7]==4 else 38)<=85-x[0]-x[j]<=44:break
                        if not max(302-total,39 if k[j+b]+k[7]==4 else 38)<=85-y[0]-y[i]<=44:break
                        if not additive(q):break
                    else:yield [[u,v,w,t],ordered,e,[list(a.values()) for a in arr]]
def parity_test(board,bank,top):
    _,k,e,arr=board
    @functools.cache
    def odd(h,s):
        out=set()
        for c in itertools.combinations_with_replacement(range(min(8+h,16)+1),4):
            if sum(c)!=s or c[2]+c[3]>24:continue
            w=sum(a&1 for a in c)
            if s+16-h>=55 and w not in top[s+16-h,16-h]:continue
            out.add(w)
        return {a for a in range(16) if a.bit_count() in out}
    v=[odd(h,s).copy() for h,s in zip(k,e)]
    L=[{} for x in v]
    for bit,edges in zip(bits,arr):
        for x,c in zip(starts[bit],edges):
            y=x+bit;s=e[x]+e[y]+c;h=k[x]+k[y]
            if s==112:R={(a,a) for a in range(16)}
            elif h in (7,8) and 32-h+s>=131:
                R={(a,b) for a in v[x] for b in v[y] if (a.bit_count(),b.bit_count(),(a^b).bit_count()) in bank[k[x],k[y],e[x],e[y],c]}
            else:continue
            L[x][y]=R;L[y][x]={(b,a) for a,b in R}
    def explore(dom,need):
        if not dom:return need==0
        x=min(dom,key=lambda i:len(dom[i]))
        for a in dom[x]:
            nxt={y:(v if y not in L[x] else {b for b in v if (a,b) in L[x][y]}) for y,v in dom.items() if y!=x}
            if explore(nxt,need^a):return True
        return False
    return explore(dict(enumerate(v)),15)
def main():
    now=cpu();neg,p=banks();boards=read(D/'base.json.gz')
    other=list(raw_boards(neg,p));assert sorted(other)==sorted(boards),(len(other),len(boards))
    top=collections.defaultdict(set)
    for n,w,sz in json.loads((J/'phase63/nextfaces/high-five.json').read_bytes()):
        c=[sum((w>>(16*i+x))&1 for x in range(16)) for i in range(5)]
        for i in range(5):top[n,c[i]].add(sum(v%2 for j,v in enumerate(c) if j!=i))
    ids=[i for i,r in enumerate(boards) if parity_test(r,p,top)]
    assert ids==json.loads((D/'parity.json').read_bytes())['checked']['ids']
    ck=dict(scalar=len(other),parity=len(ids),negative_types=[len(neg[131]),len(neg[132])],prism_keys=len(p),
        sha256=hashlib.sha256(json.dumps([sorted(other),ids],separators=(',',':')).encode()).hexdigest())
    f=D/'audit-base.json';cost=round(cpu()-now,3)
    if '--record' in sys.argv:f.write_text(json.dumps(dict(checked=ck,cpu_seconds=cost),indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==ck
    print(ck,cost)
if __name__=='__main__':main()

