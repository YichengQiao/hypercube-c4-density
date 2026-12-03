"""Test actual Q7 edges without using the SAT encodings or the matching oracle."""
from witness import domain,lo
from profiles import *
import argparse,tempfile,subprocess,time
from itertools import combinations
def validate(E):
    assert len(set(E))==len(E)
    E=set(E);cs=[0]*7
    for x,y in E:
        assert 0<=x<y<128 and (x^y).bit_count()==1
        cs[(x^y).bit_length()-1]+=1
    count=0
    for d,e in combinations([1<<i for i in range(7)],2):
        for x in range(128):
            if x & (d|e):continue
            count+=1
            assert not {(x,x+d),(x,x+e),(x+d,x+d+e),(x+e,x+d+e)}<=E
    assert count==672
    return cs
def sharp():
    src=J/'phase70/balanced.json.gz'
    p=json.loads(gzip.decompress(src.read_bytes()))['checked']['charts'][9]
    E=[tuple(q)for q in p['evidence']]
    assert validate(E)==[39,40,41,42,42,43,52]
    for d in [1,3,4]:E.remove(next((x,y)for x,y in E if y-x==1<<d))
    assert validate(E)==[39,39,41,41,41,43,52]
    return [list(q)for q in sorted(E)]
def key(a,b):
    return min(tuple(sorted(zip(a,b))),tuple(sorted(zip(b,a))))
def recount(keys):
    types,_=stats()
    totals=Counter()
    for a,b in combinations_with_replacement(types,2):
        t=types[a]*types[b] if a!=b else types[a]*(types[a]+1)//2
        for p in permutations(b):
            q=key(a,p)
            if q in keys:totals[q]+=64*t
    return totals
def check(rows):
    keys=domain();assert len(rows)==len(keys)==105
    totals=recount(set(keys));eliminated=0;n=0;dist=Counter()
    for sig,(raw,trials,z,imb,*pairs) in zip(keys,rows):
        assert raw==totals[sig] and 0<trials<=raw and len(pairs)==12 and 0<=z<2**64
        E=[];q=[]
        for h,g in enumerate([pairs[:6],pairs[6:]]):
            assert all(0<=v<2**32 for v in g)
            a=[v.bit_count() for v in g];assert sum(a)==132;q.append(a)
            for d,w in enumerate(g):
                for u in range(32):
                    if w>>u&1:
                        x=64*h+lo(u,d)
                        E.append((x,x+2**d))
        assert key(*q)==sig
        v=[x for x in range(64)if z>>x&1]
        E.extend((x,x+64)for x in v)
        assert validate(E)==[x+y for x,y in zip(*q)]+[36]
        assert imb==max(abs(sum(x>>d&1 for x in v)-18)for d in range(6))<=2
        dist[imb]+=1
        if all((a+b)%2==0 for a,b in sig):eliminated+=raw;n+=1
    return dict(raw=sum(totals.values()),raw_removed=eliminated,removed=n,positive=len(keys),
                max_deviation_0_1_2=[dist[i] for i in range(3)])
def seek():
    lines=graphs()+[[32*p+q for p,q in t]for t in domain()]
    data=''.join(' '.join(map(str,u))+'\n'for u in lines).encode()
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'probe'
        subprocess.run(['g++','-std=c++20','-march=native','-O3',D/'probe.cpp','-o',exe],check=True)
        return subprocess.check_output([exe,'1000000','0'],input=data)
def run():
    ap=argparse.ArgumentParser()
    ap.add_argument('--import-trials',type=Path);ap.add_argument('--search',action='store_true')
    a=ap.parse_args()
    t=time.process_time()
    dest=D/'witnesses.json.gz';sharp_file=D/'sharp.json'
    if a.search or a.import_trials:
        raw=seek()if a.search else a.import_trials.read_bytes()
        rows=[list(map(int,line.split()))for line in raw.splitlines()]
    else:rows=json.loads(gzip.decompress(dest.read_bytes()))['rows']
    checked=check(rows);edges=sharp()
    ck=dict(checked=checked,rows=rows)
    if a.import_trials:
        dest.write_bytes(gzip.compress(json.dumps(ck,separators=(',',':')).encode(),mtime=0))
        sharp_file.write_text(json.dumps(edges)+'\n')
    else:
        assert ck==json.loads(gzip.decompress(dest.read_bytes()))
        assert edges==json.loads(sharp_file.read_text())
    print(dict(entries=checked,sharp=len(edges),python_cpu=round(time.process_time()-t,3)))
if __name__=='__main__':run()
