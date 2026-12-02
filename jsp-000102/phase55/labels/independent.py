from decimal import Decimal,getcontext
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from math import comb
import argparse,json,time,resource
from seven import BASE,DEN,CAT,HERE

def tests():
    pairs=[]
    for plane in combinations(range(7),2):
        for displacement in combinations(sorted(set(range(7))-set(plane)),2):
            i,j=plane
            diff=sum(1<<k for k in displacement)
            for x in range(128):
                if x & ((1<<i)|(1<<j)) or x >= (x^diff): continue
                def sides(v):
                    def edge(k,u):
                        assert not (u>>k)&1
                        return 1<<(k*64+(u&((1<<k)-1))+((u>>(k+1))<<k))
                    return (edge(i,v)|edge(i,v|1<<j),edge(j,v)|edge(j,v|1<<i))
                pairs.append((*sides(x),*sides(x^diff)))
    assert len(pairs)==3360==comb(7,4)*8*12 and len(set(pairs))==3360
    return pairs

def physical(mask, pairs):
    out=0
    for a,b,c,d in pairs:
        na,nb,nc,nd=((mask&p).bit_count() for p in (a,b,c,d))
        assert na+nb<4 and nc+nd<4
        out+=(na,nb,nc,nd) in ((2,1,1,2),(1,2,2,1))
    return out

def dec(x): return str(Decimal(x.numerator)/Decimal(x.denominator))

def run():
    pairs=tests(); a,b,c,d=pairs[0]
    assert physical(a|(b&-b)|(c&-c)|d,[pairs[0]])==1
    assert physical(a|(b&-b)|c|(d&-d),[pairs[0]])==0
    table=json.loads((HERE/'seven.json').read_bytes()); rows=json.loads(CAT.read_bytes())
    for record,(_,b,ex) in zip(rows,table['rows'],strict=True):
        assert int(record[1])==ex and physical(int(record[0],16),pairs)==b
    prior=HERE.parents[1]/'phase11/transfer/optimized/replay.json'
    support=json.loads(prior.read_bytes())
    a,b,vol,N=(F(support[k]) for k in ('intercept','slope','vol','denominator'))
    assert all(F(y)>=a+int(e)*b for e,y in support['minimum_by_edge_count'].items())
    I=BASE-DEN*vol*a/N; d=DEN+DEN*vol*12*b/N
    assert d>0
    lo=I/d; rate=max(F(e*3360,b)/d for _,b,e in table['rows'])
    getcontext().prec=50; sample=F('0.59088')
    return {'Q3_support_sha256':sha256(prior.read_bytes()).hexdigest(),'I':str(I),'d':str(d),
            'intercept':str(lo),'slope':str(rate),'intercept_decimal':dec(lo),'slope_decimal':dec(rate),
            'forced_at_p_0.59088':str((sample-lo)/rate),'forced_decimal':dec((sample-lo)/rate)}

if __name__=='__main__':
    t=time.process_time(); p=argparse.ArgumentParser();p.add_argument('--save',action='store_true');o=p.parse_args()
    out=run(); dest=HERE/'checked.json'
    if o.save:dest.write_text(json.dumps(out,indent=1)+'\n')
    assert json.loads(dest.read_bytes())==out
    print(out); print(time.process_time()-t,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
