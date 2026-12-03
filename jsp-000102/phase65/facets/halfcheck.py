"""Signed seven-face counts from explicit physical edge sets; controls for the half-axis identity."""
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random
import hashlib,json,time,sys
from charges import ROOT
def main(record):
    rng=Random(683448)
    masks=[(i,1<<i,j,1<<j) for i,j in combinations(range(8),2)]
    stats=[]
    for code in range(12):
        b=code%2
        shore=[v for v in range(256) if v.bit_count()%2==b]
        others=shore[:];rng.shuffle(others)
        roots=[0,15,240] if code<6 else [0,15,243]
        roots=[v^b for v in roots];others=[v for v in others if v not in roots]
        star={v:(255 if v in roots else sum(1<<i for i in rng.sample(range(8),6 if v in others[:34] else 5))) for v in shore}
        edges={(min(v,v^(1<<i)),max(v,v^(1<<i))) for v in shore for i in range(8) if star[v]>>i&1}
        assert len(edges)==683
        data=[];axis_loss=[0]*8;O=R=0
        for i,bi,j,bj in masks:
            for val in [0,bi,bj,bi+bj]:
                xs=[v for v in shore if v&(bi+bj)==val]
                ds=[(star[v]&~(bi+bj)).bit_count() for v in xs]
                k=len(set(xs)&set(roots));s=sum(comb(t,3) for t in ds);c=ds.count(6)
                raw=316+2*c-2*s-3*k-3*(k%2)
                r,rem=divmod(raw,6);assert not rem
                data.append((i,j,val,r,k%2));O+=k%2;R+=r
                axis_loss[i]+=r;axis_loss[j]+=r
        assert 2*R==72-O
        boards=[]
        for i in range(8):
            a=1<<i
            for bit in (0,a):
                vs=[v for v in shore if v&a==bit]
                q=[(r,o) for h,j,v,r,o in data if i in (h,j) and v&a==bit]
                k=sum(v in roots for v in vs);l=sum(r for r,o in q);odd=sum(o for r,o in q)
                m=sum(star[v].bit_count()==6 and star[v]&a==0 for v in vs)
                f=sum((x&a)==(y&a)==bit for x,y in edges)
                assert 16*f+10*m+2*l+37*k+odd==4888
                boards.append([i,bit and 1,f,m,l,k,odd])
        stats.append(boards)
    checked=dict(controls=len(stats),facets=sum(map(len,stats)),histogram=[91,34,3],
                 digest=hashlib.sha256(json.dumps(stats,separators=(',',':')).encode()).hexdigest(),
                 meaning='Controls are real edge sets of the specified degrees; the algebraic identity also holds with signed losses on graphs containing squares.')
    p=ROOT/'halfcheck.json'
    if record:p.write_text(json.dumps(checked,indent=1)+'\n')
    else:assert json.loads(p.read_bytes())==checked
    print(checked)
if __name__=='__main__':main('--record' in sys.argv)
