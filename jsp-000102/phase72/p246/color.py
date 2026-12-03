"""Search for ordinary-maximal orientations of 246-trits dominated by larger graphs."""
from final import *
from trits import Solver,formula
import random
def sample(n):
    gs,_,tab=assembled()
    picks=iter(sorted(random.Random(72246).sample(range(941044),n)))
    nextid=next(picks,941044)
    base=0
    for (i,d),cc in sorted(tab.items()):
        h,qs=gs[i];quota=qs[d]
        words=[int(x,16)for x in cc]
        a,b=expand(words,quota)
        if base+len(b)>nextid:
            v=sorted(b)
            while nextid<base+len(v):
                yield nextid,i,d,h,quota,v[nextid-base],words
                nextid=next(picks,941044)
        base+=len(b)
    assert base==941044
def active_squares(h):
    rows=[]
    for w in squares():
        if w>>384&h:continue
        row=[]
        m=w%2**384
        while m:
            z=m&-m;row.append(z.bit_length());m^=z
        rows.append(row)
    return rows
def board(h):
    n=384;cs=[];extras=[[]for _ in range(385)]
    for s in range(192):
        x=2*s+1;y=x+1;n+=1
        cs.extend([[-n,x,y],[-n,-x,-y]])
    for f in active_squares(h):
        cs.append([-e for e in f])
        for e in f:
            if len(f)==2:extras[e].append(sum(f)-e)
            else:
                n+=1;extras[e].append(n)
                cs.extend([[-n,v]for v in f if v!=e])
    cs.extend([[k+1]+l for k,l in enumerate(extras[1:])])
    return n,cs
def assumptions(t):
    for s in range(192):
        v=(t>>(2*s))&3
        if v==1:yield 385+s
        else:
            yield (v-1)*(2*s+1);yield (v-1)*(2*s+2)
def subset(u,v):
    return all((u>>i&3)<=(v>>i&3)for i in range(0,384,2))
def expand_goal(q):
    return [tuple(z+(d==i)for d,z in enumerate(q))for i in range(6)]
def nearest(h,q,w,maxk=10):
    from pysat.card import CardEnc,EncType
    xq=expand_goal(q)
    # Remove individually impossible quotas before constructing counters.
    f=active_squares(h);capacity=[64]*6
    for x in f:
        if len(x)==2:
            i=next(j for j,m in enumerate(cols)if (m>>(x[0]-1))&1)
            capacity[i]-=1
    xq=[s for s in xq if all(a<=b for a,b in zip(s,capacity))]
    n,C,G=formula(h,xq,247)
    losses=[-(e+1)for e in range(384)if w>>e&1]
    for k in range(1,maxk+1):
        c=CardEnc.atmost(losses,k,top_id=n,encoding=EncType.seqcounter).clauses
        with Solver(name='cadical195',bootstrap_with=C+c)as solver:
            solver.conf_budget(20000)
            if solver.solve_limited()is not True:continue
            up=sum(1<<(v-1)for v in solver.get_model()if 1<=v<=384)
            # Trim surplus if the satisfying assignment exceeds 247.
            while up.bit_count()>247:
                j=next(i for i,z in enumerate(quotas(up))if z>q[i])
                diff=up&cols[j]&~w;up-=diff&-diff
            return up
def test(h,q,w,z):
    physical(h,[w],squares())
    assert w.bit_count()==246 and quotas(w)==q
    assert z.bit_count()>=247 and all(a>=b for a,b in zip(quotas(z),q))
    assert all((z+((2**64-1-h)<<384))&f!=f for f in squares())
def run(o):
    start=cpu();trials=0;res=[];dist=Counter();unknown=0
    file=D/'color.json.gz'
    if not o.record:
        prev=read(file.name);o.count=prev['sample_size']
    for h,sub in itertools.groupby(sample(o.count),key=lambda x:x[3]):
        n,C=board(h)
        with Solver(name='cadical195',bootstrap_with=C)as so:
            for idx,i,d,h,q,t,parents in sub:
                a=list(assumptions(t))
                trials+=1
                so.conf_budget(5000)
                x=so.solve_limited(assumptions=a)
                if x is None:unknown+=1
                if x is not True:continue
                w=sum(1<<(v-1)for v in so.get_model()if 1<=v<=384)
                assert ternary(w)==t
                z=nearest(h,q,w)
                if z is None:
                    z=min((v for v in parents if v.bit_count()>=247 and subset(t,ternary(v))),key=lambda v:(v^w).bit_count())
                test(h,q,w,z)
                distance=(z^w).bit_count();dist[distance]+=1
                res.append(dict(idx=idx,i=i,d=d,w=hex(w),upper=hex(z),changes=distance))
    ck=dict(unknown=unknown,sample_size=trials,terminal=len(res),dist=sorted(map(list,dist.items())),records=res)
    if o.record:file.write_bytes(gzip.compress(json.dumps(dict(checked=ck,cpu_s=cpu()-start),separators=(',',':')).encode(),mtime=0))
    else:assert ck==prev
    print(trials,len(res),dist,cpu()-start)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--count',type=int,default=400)
    p.add_argument('--record',action='store_true');run(p.parse_args())
