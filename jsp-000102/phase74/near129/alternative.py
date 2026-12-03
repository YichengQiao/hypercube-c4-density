"""Second placement scan, for one even ordinary direction only."""
from pathlib import Path
import sys,hashlib,inspect,collections
P=Path(__file__).resolve().parent
F=P.parent/'direct'
sys.path.insert(0,str(F))
from far import *
def h(b):return hashlib.sha256(b).hexdigest()
def gpu():
    a=(F/'check.cu').read_text()
    assert 'STRIDE*d' in a
    return a.replace('STRIDE*d','width*d').replace('int start){','int start,int width){')
def engine():
    s=source().replace('==246','==247')
    s=s.replace('for(int seed=0;seed<122;','int amount,mass;inp>>amount>>mass;for(int seed=0;seed<amount;').replace('3375360','mass')
    s=s.replace('map<S,vector<G>>tab;','map<S,vector<G>>tab;int n;inp>>n;set<S>need;while(n--){S s;for(int&v:s)inp>>v;need.insert(s);}')
    s=s.replace('G u[32]={};','S s;for(int d=0;d<6;d++)s[axes[i][d]]=popcount(raw[d]);if(!need.count(s))continue;G u[32]={};')
    # Second pass of a bank is unnecessary unless the bound has increased.
    s=s.replace('swap(extra[i],t[i].cap);','{swap(extra[i],t[i].cap);if(t[i].cap<=extra[i])t[i].cap=-1;}')
    gpu=(J/'phase72/bulk/gpu.hpp').read_text().replace('int cap=','int width;int cap=').replace('bank.fill(v);','width=b.b.size();bank.fill(v);').replace('&cap,&lo','&cap,&lo,&width')
    gpu=gpu.replace('check(cuCtxSynchronize());','while(cuStreamQuery(0)==CUDA_ERROR_NOT_READY) usleep(160);check(cuCtxSynchronize());')
    return s.replace('#include "gpu.hpp"','#include <unistd.h>\n'+gpu).encode()
def mkbank(q):
    rows,types,mass=bank([q])
    raw=[str(len(types))]+[' '.join(map(str,v)) for v in types]+[f"{len(rows)} {mass}"]
    mult=collections.Counter(tuple(sorted(z)) for z in types)
    denom={s:len(set(permutations(s)))for s in mult}
    for r in rows:
        s=tuple(sorted(x.bit_count()for x in r[:6]));v=r[6]*mult[s]
        assert v%denom[s]==0
        raw.append(' '.join(map(str,r[:6]+[v//denom[s]])))
    return ('\n'.join(raw)+'\n').encode(),mass
def main(o):
    t=cpu();w=o.work
    if o.kernel:
        (w/'lower.cu').write_text(gpu());return
    fn=P/'keep1.json'
    r=json.loads(fn.read_text())['checked'];data=w/'keep1.txt'
    assert seal(data)==r['sha']
    cmd=['g++','-O3','-std=c++20','-march=native']
    
    if o.gap:
        inp=(w/f'group{o.gap}').read_bytes()
    else:
        subprocess.run([*cmd,F/'sort.cpp','-o',w/'sort'],check=True)
        with data.open("rb")as f:inp=subprocess.check_output([w/'sort'],stdin=f)
    jobs=defaultdict(list)
    for line in inp.splitlines(keepends=True):
        q=tuple(map(int,line.split()[-6:]));jobs[q].append(line)
    src=engine()
    extra=['-DGPU','-I'+o.include,'-L/usr/lib/wsl/lib','-lcuda'] if o.ptx else []
    exe=w/'engine'
    subprocess.run([*cmd,'-x','c++','-','-o',exe,*extra],input=src,check=True)
    for i,q in enumerate(sorted(jobs,key=lambda k:(len(jobs[k]),k))):
        if i not in o.parts:continue
        t0=cpu();start=time.monotonic()
        f=P/f'far{i}.json'
        name='-'.join(map(str,q[-1:]+q[:-1]))
        assert o.gap or len(jobs[q])==r['hist'][name]
        rows=jobs[q][::o.stride]
        data=b''.join(rows)
        forms,mass=mkbank(q)
        b=w/f'bank{i}';b.write_bytes(forms)
        near=w/f'input{i}';near.write_bytes(data)
        out=w/f'out{i}'
        print(i,len(rows),q,mass,flush=True)
        with near.open('rb')as a,out.open('wb')as o1:
            subprocess.run([exe,b,'96',o.ptx or 'cpu'],stdin=a,stdout=o1,check=True,timeout=o.timeout)
        v=[list(map(int,l.split())) for l in out.open()]
        assert len(rows)==len(v)and all(i==j and x>=y>=z>=0 for i,(j,x,y,z)in enumerate(v))
        ck=dict(gap=o.gap,group=h(inp),raw=r['sha'],source=h(src),cuda=h(gpu().encode()),bank=h(forms),mass=mass,q=list(q),input=h(data),
                count=len(rows),sums=list(map(sum,zip(*v)))[1:],bad=[l for l in v if l[-1]],output=seal(out))
        z=dict(checked=ck,cpu_s=round(cpu()-t0,3),wall_s=round(time.monotonic()-start,3),
               peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,ptx=seal(o.ptx)if o.ptx else None)
        print(str(z)[:1200],flush=True)
        if o.stride==1:
            if o.record:f.write_text(json.dumps(z,indent=2)+'\n')
            assert ck==json.loads(f.read_text())['checked']
    print('total CPU',cpu()-t,flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("work",type=Path);p.add_argument("--record",action='store_true');p.add_argument('--kernel',action='store_true')
    p.add_argument('--ptx',type=Path);p.add_argument('--parts',type=int,nargs='+',default=list(range(5)))
    p.add_argument('--gap',type=int,default=10);p.add_argument('--stride',type=int,default=1);p.add_argument('--timeout',type=int,default=2400)
    p.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    main(p.parse_args())



