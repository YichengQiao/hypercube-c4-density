"""Five live physical charts. Ask for an actual square of even occupancy."""
import argparse,gzip,hashlib,itertools,json,resource,subprocess,tempfile,time
from pathlib import Path
from physical import BONDS,P,J,encode,graph,inspect,cpu,wire,block
def even(H,top):
    # A selector may be true only if its concrete face has even occupancy.
    ix={edge:j for j,edge in enumerate(BONDS,1)}
    selectors=[];cs=[]
    for i,j in itertools.combinations(range(7),2):
        for x in range(128):
            a=x^(1<<i);b=x^(1<<j);z=a^(1<<j)
            if min(a,b)<x:continue
            horizontal=[];v=0
            for l,r in ((x,a),(x,b),(a,z),(b,z)):
                if r-l==64:v+=1-(H>>l&1)
                else:horizontal.append(ix[l,r])
            top+=1;selectors.append(top)
            for bits in itertools.product(range(2),repeat=len(horizontal)):
                if (sum(bits)+v)%2==0:continue
                cs.append([-top]+[-q if bit else q for q,bit in zip(horizontal,bits)])
    assert len(selectors)==672
    return top,cs+[selectors]
def main():
    a=argparse.ArgumentParser();a.add_argument('--record',action='store_true');a.add_argument('--budget',type=int,default=10000);p=a.parse_args()
    if p.record:from pysat.solvers import Solver
    t=time.monotonic();start=cpu()
    charts=json.loads(gzip.decompress((P/'classes.json.gz').read_bytes()))
    rows=json.loads(gzip.decompress((P/'part-0-597-1-10000.json.gz').read_bytes()))['checked']
    ids=[r[0] for r in rows if not r[1]];assert len(ids)==5
    path=P/f'even-{p.budget}.json.gz';old=[] if p.record else json.loads(gzip.decompress(path.read_bytes()))['checked'];records=[]
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp);cc=d/'cc';subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',cc],capture_output=True,check=True)
        for no,i in enumerate(ids):
            H,tar,_=charts[i];H=int(H,16);n,cs=encode(H,tar);N,pcs=even(H,n);cs=cs+pcs;raw=wire(N,cs)
            if p.record:
                with Solver(name='cadical195',bootstrap_with=cs,with_proof=True) as s:
                    s.conf_budget(p.budget);ans=s.solve_limited();word='';pf=b''
                    if ans is False:pf=('\n'.join(s.get_proof())+'\n').encode()
                    if ans is True:word=hex(sum(1<<(j-1) for j in s.get_model() if 1<=j<=384))
            else:_,ans,word,pf,sha=old[no];pf=bytes.fromhex(pf)
            if ans is True:
                ee=graph(H,int(word,16));ds,hist=inspect(ee);assert ds==[*tar,52] and hist[0]+hist[2]>0
                edgefile=P/f'even-{i}.edges';eb=''.join(f'{x} {y}\n' for x,y in sorted(ee)).encode()
                if p.record:edgefile.write_bytes(eb)
                assert eb==edgefile.read_bytes()
            if ans is False:
                (d/'f').write_bytes(raw);(d/'p').write_bytes(pf)
                out=subprocess.run([cc,'f','p','-C'],cwd=d,capture_output=True);assert out.returncode==0 and b's VERIFIED' in out.stdout
            records.append([i,ans,word,pf.hex(),hashlib.sha256(raw).hexdigest()]);print(i,ans,len(pf),flush=True)
    use=dict(cpu=round(cpu()-start,3),wall=round(time.monotonic()-t,3))
    if p.record:path.write_bytes(gzip.compress(json.dumps(dict(checked=records,usage=use),separators=(',',':')).encode(),mtime=0))
    else:assert records==old
    print(use)
if __name__=='__main__':main()

