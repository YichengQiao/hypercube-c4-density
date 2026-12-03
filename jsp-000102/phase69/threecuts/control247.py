"""Positive control at 299 edges. Check raw vertex pairs, squares and every CNF clause."""
import argparse,gzip,hashlib,json,time
from solve247 import D,physical,witness
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');op=ap.parse_args()
    start=time.process_time()
    ef=D/'control247.edges';mf=D/'control247.json'
    if op.record:
        from pysat.solvers import Solver
        saved=json.loads(gzip.decompress((D.parent/'middle/controls.json.gz').read_bytes()))
        source=saved['checked']['witnesses'][0]['edges']
        # Match a directional quota from the negative suite, with different sites and group totals.
        relabel=lambda x:sum((x>>old&1)<<new for new,old in enumerate([0,3,2,4,1,5,6]))
        rows=sorted(tuple(sorted(map(relabel,e)))for e in source)
        ef.write_bytes(''.join('%d %d\n'%e for e in rows).encode())
    rows=[tuple(map(int,r.split()))for r in ef.read_text().splitlines()]
    assert len(rows)==len(set(rows))==299
    assert all(0<=x<y<128 and (x^y).bit_count()==1 for x,y in rows)
    H=sum(1<<x for x in range(64)if (x,x+64)not in rows)
    ds=[sum(y-x==2**i for x,y in rows)for i in range(6)]
    assert ds==[40,40,42,42,41,42]
    c=[0]*8
    for x,y in rows:
        a,b=(x//16)%4,(y//16)%4
        if y-x==64:continue
        k=a if a==b else {(0,1):4,(2,3):5,(0,2):6,(1,3):7}[a,b]
        c[k]+=1
    nv,cs,slots=physical(H,ds,c)
    bits=[(x,y) in rows for x,y,k in slots]
    w=sum(1<<j for j,v in enumerate(bits)if v);witness(H,ds,c,w)
    if op.record:
        with Solver(name='cadical195',bootstrap_with=cs)as s:
            assert s.solve(assumptions=[i if b else -i for i,b in enumerate(bits,1)])
            model=sum(1<<(i-1)for i in s.get_model() if i>0)
    else:model=int(json.loads(mf.read_bytes())['model'],16)
    assert model%(2**384)==w and 0<=model<2**nv
    assert all(any(bool(model>>(abs(k)-1)&1)==(k>0)for k in row)for row in cs)
    r=dict(sha256=hashlib.sha256(ef.read_bytes()).hexdigest(),holes=hex(H),
           holes_per_quadrant=[(H>>(16*i)&65535).bit_count()for i in range(4)],
           directions=ds+[52],groups=c,variables=nv,clauses=len(cs),model=hex(model))
    if op.record:mf.write_text(json.dumps(r,indent=2)+'\n')
    else:assert r==json.loads(mf.read_bytes())
    print('299 edges, 672 squares, SAT',r['holes_per_quadrant'],ds,c,nv,len(cs),round(time.process_time()-start,4))
if __name__=='__main__':main()

