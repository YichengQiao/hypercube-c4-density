"""Exact pointed near-facet terminals for a complete named directional spectrum."""
import argparse, collections, gzip, json, subprocess, sys, tempfile
from pathlib import Path
from scan import D,J,cpu,sha
sys.path.insert(0,str(J/'phase68/next12'))
from labelled import encode
sys.path.insert(0,str(J/'phase68/joint'))
from orbits import ordered

def classify(raw,idx):
    sources=collections.Counter(ordered({'holes':str(int(m,16)),'degrees':v}) for s,m,*v in raw if idx==s)
    ds=next(iter(sources))[0]
    moves=[(1<<i,sum(1<<x for x in range(64) if not x>>i&1),0) for i in range(6)]
    for i in range(5):
        if ds[i]!=ds[i+1]:continue
        d=1<<i;m=sum(1<<x for x in range(64) if x>>i&3==1)
        moves.append((d,m,((1<<64)-1)^(m|(m<<d))))
    unresolved={m:k for (_,m),k in sources.items()}; classes=[]
    while unresolved:
        start=min(unresolved);seen={start};queue=[start]
        for x in queue:
            for d,l,stay in moves:
                y=(x&stay)|((x&l)<<d)|((x>>d)&l)
                if y not in seen:seen.add(y);queue.append(y)
        mult=sum(unresolved.pop(m,0) for m in seen)
        classes.append((min(seen),mult))
    return ds,sorted(classes)

def check_witness(model,h,ds):
    g=set();i=0
    for x in range(64):
        for j in range(6):
            y=x^(1<<j)
            if x>y:continue
            for top in (0,64):
                i+=1
                if i in model:g.add((x+top,y+top))
    # Remove any surplus while preserving the designated per-axis counts.
    for j,target in enumerate(ds):
        found=sorted(e for e in g if e[0]^e[1]==1<<j)
        assert len(found)>=target; g.difference_update(found[target:])
    g.update((x,x+64) for x in range(64) if not h>>x&1)
    for x in range(128):
        for i in range(7):
            for j in range(i):
                a,b=1<<i,1<<j
                if x&(a|b):continue
                assert not {(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)}<=g
    assert len(g)==299
    return [list(e) for e in sorted(g)]

def main():
    p=argparse.ArgumentParser();p.add_argument('minimum',type=int);p.add_argument('index',type=int);p.add_argument('--record',action='store_true');p.add_argument('--first',action='store_true');p.add_argument('--quota',action='store_true');p.add_argument('--limit',type=int);args=p.parse_args()
    t=cpu()
    src=D/f'rows-{args.minimum}.json.gz';raw=json.loads(gzip.decompress(src.read_bytes()))['checked']['rows']
    if args.quota:
        qfile=D/f'quota-{args.minimum}.json.gz'
        q=json.loads(gzip.decompress(qfile.read_bytes()))['checked'];assert q['input_sha']==sha(src.read_bytes())
        raw=[raw[i] for i in q['ids']]
    ds,classes=classify(raw,args.index)
    print('start',ds,len(classes),'orbits',flush=True)
    filename=D/f'term-{args.minimum}-{args.index}{"-q" if args.quota else ""}{"-first" if args.first else ""}{("-L"+str(args.limit)) if args.limit else ""}.json.gz'
    old={} if args.record else json.loads(gzip.decompress(filename.read_bytes()))['checked']
    if args.record:from pysat.solvers import Solver
    records=[]
    with tempfile.TemporaryDirectory() as tmp:
        w=Path(tmp);subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',w/'drat'],check=True,capture_output=True)
        for k,(h,mul) in enumerate(classes[:args.limit]):
            nv,cs=encode(h,ds);cnf=(f'p cnf {nv} {len(cs)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in cs)).encode()
            if args.record:
                with Solver(name='cadical195',bootstrap_with=cs,with_proof=True) as sol:
                    sol.conf_budget(5000);status=sol.solve_limited()
                    if status is True: evidence=check_witness(set(sol.get_model()),h,ds)
                    elif status is False: evidence=('\n'.join(sol.get_proof())+'\n').encode().hex()
                    else:evidence=None
            else:
                row=old['cases'][k];status,evidence=row['answer'],row['evidence']
                if status:
                    point={(x,y) for x,y in evidence};bits=set();n=0
                    for x in range(64):
                        for j in range(6):
                            y=x^(1<<j)
                            if x>y:continue
                            for b in (0,64):
                                n+=1
                                if (x+b,y+b) in point:bits.add(n)
                    assert check_witness(bits,h,ds)==evidence
            if status is False:
                (w/'f').write_bytes(cnf);(w/'p').write_bytes(bytes.fromhex(evidence))
                rv=subprocess.run([w/'drat','f','p','-C'],cwd=w,check=True,capture_output=True)
                assert b's VERIFIED' in rv.stdout
            records.append(dict(holes=hex(h),mul=mul,answer=status,cnf_sha=sha(cnf),evidence=evidence))
            if args.first and status is True:break
    data=dict(source=src.name,sha=sha(src.read_bytes()),degrees=list(ds),geometric_orbits=len(classes),geometric_rows=sum(m for _,m in classes),cases=records)
    if args.quota:data['quota_sha']=sha(qfile.read_bytes())
    counts=collections.Counter(str(r['answer']) for r in records)
    usage=round(cpu()-t,3)
    if args.record:filename.write_bytes(gzip.compress(json.dumps(dict(checked=data,cpu_s=usage),separators=(',',':')).encode(),mtime=0))
    else:assert data==old
    print(counts,usage,filename.stat().st_size)
if __name__=='__main__':main()
