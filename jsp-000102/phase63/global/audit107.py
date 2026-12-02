"""Standalone re-enumeration from Q3, physical positive controls and the four parallel restrictions."""
from itertools import combinations
from pathlib import Path
import subprocess,resource,tempfile,gzip,json,hashlib,time,argparse
HERE=Path(__file__).resolve().parent
BASE=18575904
def source(m):
    def act(w,p):
        return sum(1<<p[i] for i in range(32) if w>>i&1)
    gens=[[x^1 for x in range(32)]]
    for i in range(4):gens.append([x^(3<<i) if (x>>i^x>>(i+1))&1 else x for x in range(32)])
    trail=[BASE];seen=set(trail)
    for w in trail:
        for t in gens:
            a=act(w,t)
            if a not in seen:seen.add(a);trail.append(a)
    assert len(seen)==960
    found=[]
    for i,j in combinations(range(7),2):
        ad=[k for k in range(7) if k not in (i,j)]
        words=[]
        for r in [0,1<<i,1<<j,(1<<i)|(1<<j)]:
            lab=[r+sum(((x>>t)&1)<<k for t,k in enumerate(ad)) for x in range(32)]
            words.append(sum(((m>>v)&1)<<k for k,v in enumerate(lab)))
        if all(w in seen for w in words):found.append([ad,words])
    assert len(found)==3
    return found
def check_witness(line,target):
    _,hole,a,ah,b,bh=line.split();hole,a,ah,b,bh=map(int,(hole,a,ah,b,bh))
    words=[a+(ah<<64),b+(bh<<64)];ed=[(x,x^(1<<j)) for j in range(5) for x in range(32) if not(x>>j&1)]
    E=[[x+32*i,y+32*i] for i,w in enumerate(words) for n,(x,y) in enumerate(ed) if w>>n&1]
    horiz=len(E);E.extend([x,x+32] for x in range(32) if not hole>>x&1)
    neighbors=[set() for _ in range(64)]
    for x,y in E:
        assert (x^y).bit_count()==1 and y not in neighbors[x];neighbors[x].add(y);neighbors[y].add(x)
    assert horiz==target and all(len(neighbors[x]&neighbors[y])<=1 for x in range(64) for y in range(x))
    return dict(hole=hole,horizontal=horiz,lower=hex(words[0]),upper=hex(words[1]),edges=len(E),four_cycles=0)
def run():
    pinned='0x1802bd44db20810718e20044002e817'
    upstream=HERE.parent/'transfer/periods.json.gz'
    if upstream.is_file():
        r=json.loads(gzip.decompress(upstream.read_bytes()))['charts'][2613];assert r[0]==pinned and r[1]==13440
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'detect';subprocess.run(['g++','-std=c++20','-O3','-march=native',HERE/'layers107.cpp','-o',exe],check=True)
        def one(mask,target):
            s=subprocess.check_output([exe,str(mask),str(target)],text=True).splitlines();numbers=list(map(int,s[-1].split()))
            return [mask,target,numbers,check_witness(s[0],target) if len(s)==2 else None]
        neg=one(BASE,107);assert neg[2][2:7]==[960,103483,1817,42,101128320] and neg[-1] is None
        return dict(cpp_sha256=hashlib.sha256((HERE/'layers107.cpp').read_bytes()).hexdigest(),
                    chart=pinned,slices=source(int(pinned,16)),runs=[neg,one(BASE,106),one(18579672,107)])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');args=p.parse_args()
    start=time.monotonic();got=run();ch=resource.getrusage(resource.RUSAGE_CHILDREN)
    cost=[round(time.process_time()+ch.ru_stime+ch.ru_utime,3),round(time.monotonic()-start,3),ch.ru_maxrss]
    f=HERE/'audit107.json'
    if args.record:f.write_text(json.dumps(dict(checked=got,cost=cost),indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==got
    print(got['runs'][0][2],got['runs'][1][-1],cost)
