"""Enumerate physical edge assignments; independently certify exhaustion via a single static DRAT per chart."""
import argparse, collections, gzip, hashlib, itertools, json, resource, subprocess, sys, tempfile, time
from pathlib import Path
P=Path(__file__).resolve().parent; J=P.parents[1]
sys.path.insert(0,str(J/'phase68/next12'))
from labelled import encode
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN);return time.process_time()+r.ru_utime+r.ru_stime
BONDS=[]
for x in range(64):
    for i in range(6):
        y=x^(1<<i)
        if y>x:
            for l in (0,64):BONDS.append((x+l,y+l))
assert len(BONDS)==384
def graph(H,w):
    return [e for i,e in enumerate(BONDS) if w>>i&1]+[(x,x+64) for x in range(64) if not H>>x&1]
def inspect(g):
    assert len(g)==len(set(g)) and all(0<=x<y<128 and (x^y).bit_count()==1 for x,y in g)
    g=set(g);ds=[sum(y-x==1<<i for x,y in g) for i in range(7)];sf=[0]*5
    for x in range(128):
        for i in range(7):
            y=x^(1<<i)
            if y<x:continue
            for j in range(i):
                v=x^(1<<j)
                if v<x:continue
                z=v^(1<<i);sf[sum(b in g for b in ((x,y),(x,v),(y,z),(v,z)))]+=1
    assert sum(sf)==672 and sf[-1]==0
    return ds,sf
def block(w):
    return [-i-1 if w>>i&1 else i+1 for i in range(384)]
def wire(n,cs):
    return ('p cnf %d %d\n'%(n,len(cs))+''.join(' '.join(map(str,r))+' 0\n' for r in cs)).encode()
def main():
    q=argparse.ArgumentParser();q.add_argument('--record',action='store_true');q.add_argument('--lo',type=int,default=0);q.add_argument('--hi',type=int,default=597);q.add_argument('--cap',type=int,default=256);q.add_argument('--budget',type=int,default=1500);q.add_argument('--sample',type=int,default=0);a=q.parse_args()
    tables=json.loads(gzip.decompress((P/'classes.json.gz').read_bytes()))
    ids=list(range(a.lo,min(a.hi,len(tables))))
    if a.sample:ids=[(j*151)%len(tables) for j in range(a.sample)]
    basename=(f'sample-{a.sample}' if a.sample else f'part-{a.lo}-{a.hi}')+f'-{a.cap}-{a.budget}'
    f=P/(basename+'.json.gz');states=[] if a.record else json.loads(gzip.decompress(f.read_bytes()))['checked']
    t=time.monotonic();c=cpu();packed=[];allcount=0;nonodd=0
    if a.record:from pysat.solvers import Solver
    with tempfile.TemporaryDirectory() as tmp:
        td=Path(tmp);checker=td/'d';subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',checker],check=True,capture_output=True)
        for pos,idx in enumerate(ids):
            hh,target,mul=tables[idx];H=int(hh,16);n,cs=encode(H,target)
            if a.record:
                mats=[];proof=b'';closed=False
                with Solver(name='cadical195',bootstrap_with=cs,with_proof=True) as sol:
                    while len(mats)<a.cap:
                        sol.conf_budget(a.budget);ans=sol.solve_limited()
                        if ans is not True:
                            closed=ans is False
                            if closed and not mats:proof=('\n'.join(sol.get_proof())+'\n').encode()
                            break
                        w=sum(1<<(i-1) for i in sol.get_model() if 1<=i<=384);assert w.bit_count()==248 and w not in mats
                        mats.append(w);sol.add_clause(block(w))
                if closed and mats:
                    with Solver(name='cadical195',bootstrap_with=cs+[block(w) for w in mats],with_proof=True) as sol:
                        sol.conf_budget(max(20000,10*a.budget));assert sol.solve_limited() is False
                        proof=('\n'.join(sol.get_proof())+'\n').encode()
            else:
                r=states[pos];assert r[0]==idx
                closed=r[1];mats=[int(z,16) for z in r[2]];proof=bytes.fromhex(r[3])
            assert len(mats)==len(set(mats))
            for w in mats:
                ds,sf=inspect(graph(H,w));assert ds==[*target,52] and sum(ds)==300
                if sf[0]+sf[2]>0:nonodd+=1
            if closed:
                (td/'cnf').write_bytes(wire(n,cs+[block(w) for w in mats]));(td/'drat').write_bytes(proof)
                result=subprocess.run([checker,'cnf','drat','-C'],cwd=td,capture_output=True)
                assert result.returncode==0 and b's VERIFIED' in result.stdout,(idx,result.stdout[-400:])
            rec=[idx,closed,[hex(w) for w in mats],proof.hex()]
            if a.record:packed.append(rec)
            else:assert rec==states[pos]
            allcount+=len(mats)
    records=packed if a.record else states
    use=dict(cpu=round(cpu()-c,3),wall=round(time.monotonic()-t,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if a.record:f.write_bytes(gzip.compress(json.dumps(dict(checked=packed,usage=use),separators=(',',':')).encode(),mtime=0))
    print(basename,len(ids),'closed',sum(v[1] for v in records),'feasible charts',sum(bool(v[2]) for v in records),'graphs',allcount,'nonodd',nonodd,use,flush=True)
if __name__=='__main__':main()

