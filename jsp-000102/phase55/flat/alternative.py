"""Four axial side traces determine the unknown edges; eight or ten sides test them."""
from functools import lru_cache
from itertools import product
from pathlib import Path
import json,resource,sys,time

P=Path(__file__).resolve().parent
def bits(w):
    while w:
        x=w&-w;w^=x;yield x.bit_length()-1
def inflate(w,seq):return sum(1<<seq[j] for j in bits(w))
def pull(w,seq):return sum((w>>j&1)<<i for i,j in enumerate(seq))
def eid(n,x,i):
    return i*(1<<(n-1))+(x&((1<<i)-1))+((x>>(i+1))<<i)
@lru_cache(None)
def cuts(n):
    out=[]
    for i in range(n):
        for b in (0,1):
            vs=[(x&((1<<i)-1))|((x>>i)<<(i+1))|(b<<i) for x in range(1<<(n-1))]
            es=[eid(n,vs[x],j+(j>=i)) for j in range(n-1) for x in range(1<<(n-1)) if not (x>>j)&1]
            out.append((vs,es))
    return out
def solve(w,n,allowed):
    opts=[]
    for vs,es in cuts(n):
        mask=inflate((1<<len(vs))-1,vs)|(inflate((1<<len(es))-1,es)<<(1<<n))
        es2=[(1<<n)+j for j in es]
        rows={inflate(int(v,16),vs)|inflate(int(t,16),es2) for v,t in allowed[hex(pull(w,es))]}
        opts.append((mask,rows))
    paired=[]
    for i in range(n):
        first,u=opts[2*i];second,v=opts[2*i+1]
        assert not first&second
        paired.append((first|second,[a|b for a in u for b in v]))
    paired.sort(key=lambda x:len(x[1]))
    (m,a),(t,b)=paired[:2]; common=m&t
    assert (m|t).bit_count()==(n+2)*(1<<(n-1))
    solutions=set()
    for x in a:
        for y in b:
            if (x^y)&common:continue
            z=x|y
            if all((z&mask) in rows for mask,rows in opts):solutions.add(z)
    return solutions

def main():
    st=time.process_time();d=json.loads((P.parents[1]/'phase53/price/physical.json').read_bytes())
    total=0;num=0
    for root,ds in d['6']['domains'].items():
        known={int(v,16)|(int(t,16)<<64) for v,t in ds}
        assert solve(int(root,16),6,d['5']['domains'])==known
        total+=len(known);num+=1
    assert num==116 and total==355
    births=[len(solve(int(w,16),7,d['6']['domains'])) for w in d['words']]
    assert births==[0]*10
    result=dict(rooted_seven=total,number_of_six_roots=num,extensions_over_ten_seven_roots=births)
    cost=dict(cpu_s=round(time.process_time()-st,3),peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    file=P/'alternative.json'
    if '--record' in sys.argv:file.write_text(json.dumps(dict(checked=result,cost=cost),indent=1)+'\n')
    else:assert result==json.loads(file.read_bytes())['checked']
    print(result,cost)
if __name__=='__main__':main()
