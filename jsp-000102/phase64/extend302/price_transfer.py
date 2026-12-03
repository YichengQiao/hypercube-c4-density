"""Transport any valid nonnegative price along every signed permutation preserving the target counts."""
from dual import *

def keys():
    out=[]
    for axes in combinations(range(7),4):
        mask=sum(1<<d for d in axes)
        for x in range(128):
            if not x&mask:out.extend((mask,x,j) for j in range(7))
    for k in range(1,7):
        for axes in combinations(range(7),k):
            mask=sum(1<<d for d in axes)
            for x in range(128):
                if not x&mask:
                    if k>=2:out.append((mask,x,7))
                    out.append((mask,x,8))
    return out

def main(record):
    st=time.monotonic();c=time.process_time();L,_,_=sources();quotes0,_=quotes()
    rules=json.loads((D/'dual.json').read_bytes())['checked']
    rkeys=keys();idx={v:i for i,v in enumerate(rkeys)}
    rhs=[data(g,quotes0)[1] for g in L];assert len(rkeys)==len(rhs[0])==len(idx)
    facts=D/'transferred.json'
    fallback=json.loads(facts.read_bytes())['checked'] if not record else None
    if record:
        sys.path.insert(0,str(D.parents[1]/'phase9/upper/.deps'));import numpy as np
        table=np.array(rhs,dtype=np.int32);best=[(10**30,None) for _ in L]
    else:best=[(v[0],v[1:]) for v in fallback]
    for ri,r in enumerate(rules):
        assert verify(L[r['fixed']],quotes0,r)==r['numerator']
        raw=r['numerator']-sum(t*rhs[r['fixed']][i] for i,t in r['prices'])
        terms=[rkeys[i] for i,t in r['prices']];times=[t for i,t in r['prices']]
        if record:
            weight=np.array(times,dtype=np.int64);assert int(weight.sum())*max(max(x) for x in rhs)<2**60
        for p1 in permutations(range(3)):
            for p2 in permutations(range(3,6)):
                p=p1+p2+(6,)
                if not record and not any(x[1][0]==ri and x[1][1]==list(p) for x in best):continue
                image=[sum(((x>>d)&1)<<p[d] for d in range(7)) for x in range(128)]
                oriented=[(image[m],image[x],t) for m,x,t in terms]
                if record:
                    positions=np.array([[idx[m,(x^tr)&~m,j] for m,x,j in oriented] for tr in range(128)])
                    vals=table[:,positions]@weight+raw
                    for j in range(len(L)):
                        tr=int(vals[j].argmin());v=int(vals[j,tr])
                        if v<best[j][0]:best[j]=(v,[ri,list(p),tr])
                else:
                    for j,(v,[target,perm,tr]) in enumerate(best):
                        if target!=ri or list(p)!=perm:continue
                        assert v==raw+sum(t*rhs[j][idx[m,(x^tr)&~m,f]] for (m,x,f),t in zip(oriented,times))
    found=[[v,*tag] for v,tag in best]
    if record:
        ch=resource.getrusage(resource.RUSAGE_CHILDREN)
        facts.write_text(json.dumps(dict(checked=found,cost=dict(cpu_seconds=round(time.process_time()-c+ch.ru_utime+ch.ru_stime,3),
                    wall_seconds=round(time.monotonic()-st,3),peak_kib=max(ch.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))),indent=1)+'\n')
    else:assert found==fallback
    print([v[0]//(1<<20) for v in found])
if __name__=='__main__':main('--record' in sys.argv)
