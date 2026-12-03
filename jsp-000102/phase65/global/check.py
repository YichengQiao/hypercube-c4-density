"""Physical signed-face tests and exact marginal enumeration for three full roots."""
from collections import Counter
from itertools import combinations,permutations
from math import comb
from pathlib import Path
import argparse,hashlib,json,random,time
HERE=Path(__file__).resolve().parent
XS=[x for x in range(256) if not x.bit_count()%2]
PAIRS=list(combinations(range(8),2));TRIP=list(combinations(range(8),3))
ROOTS={'444':(0,15,51),'446':(0,15,113),'448':(0,15,240),'466':(0,15,243)}
def count(v):return int(v).bit_count()
def face_addr(f,x):return x&~f
def crossings(edges):
    masks=[0]*256
    for x,y in edges:
        m=x^y;assert 0<=x<256 and 0<=y<256 and count(m)==1 and not masks[x]&m
        masks[x]|=m;masks[y]|=m
    return masks
def physical(edges):
    v=crossings(edges);q2=0
    for i,j in PAIRS:
        t=1<<i|1<<j
        q2+=sum((v[x]&t==t and v[x^t]&t==t) for x in XS)//1
    # every physical square is visited at its two even endpoints
    assert q2%2==0
    if q2:return dict(edges=len(edges),squares=q2//2)
    report=[]
    for b in (0,1):
        sh=[x^b for x in XS];roots={x for x in sh if v[x]==255}
        holes=[]
        for T in TRIP:
            f=sum(1<<i for i in T)
            for a in range(256):
                if f&a:continue
                flags=sum((v[x]&f==f) for x in sh if face_addr(f,x)==a)
                assert flags<=1
                if flags==0:holes.append((f,a))
        cost=Counter();pos=Counter()
        for i,j in PAIRS:
            n=1<<i|1<<j;f=255^n
            for a in (0,1<<i,1<<j,n):
                xs=[x for x in sh if x&n==a];ds=[count(v[x]&f) for x in xs]
                S=sum(comb(d,3) for d in ds);L=sum(d<=2 for d in ds);c=ds.count(6);k=sum(x in roots for x in xs)
                assert 160-S==sum(not(t&n) and h&n==a for t,h in holes)
                debit=316+4*L+2*c-2*S-3*k-3*(k%2)
                assert debit>=0 and debit%6==0
                cost[i,j]+=debit//6
                for axis in (i,j):
                    pos[axis,'crowd']+=c;pos[axis,'low']+=L;pos[axis,'S']+=S;pos[axis,'odd']+=k%2
        assert len(holes)==1792-sum(comb(count(v[x]),3) for x in sh)
        for i in range(8):
            u=1<<i
            hits=sum(bool(v[x]&u) for x in sh)
            assert hits==sum((a^y)==u for a,y in edges)
            ell=sum(cs for p,cs in cost.items() if i in p)
            # Count triples from their chosen three arms, then choose the fourth unrelated normal.
            s_i=4*sum(comb(count(v[x]&~u),3) for x in sh)
            assert s_i==pos[i,'S']
            c_i=lo_i=0
            for x in sh:
                # After omitting i, six residual arms remain following omission of j;
                # j is selected or missing among the seven possible axes.
                a=count(v[x]&~u)
                c_i+=a*(a==7)+(7-a)*(a==6)
                lo_i+=a*(a-1<=2)+(7-a)*(a<=2)
            assert (c_i,lo_i)==(pos[i,'crowd'],pos[i,'low'])
            assert 6*ell==8848+4*lo_i+2*c_i-2*s_i-21*len(roots)-3*pos[i,'odd']
        report.append(dict(degrees=sorted(Counter(count(v[x]) for x in sh).items()),roots=sorted(roots),
                           total_loss=sum(cost.values()),starless_three_faces=len(holes)))
    return dict(edges=len(edges),squares=0,shores=report)
def geometry(R):
    ds=lambda m:[sum(r&m==a for r in R) for a in range(256) if not a&~m]
    omega={p:sum(z%2 for z in ds((1<<p[0])|(1<<p[1]))) for p in PAIRS}
    cls=[tuple((r^R[0])>>i&1 for r in R[1:]) for i in range(8)]
    a=[sum(t!=(0,0) and t!=s and s!=(0,0) for s in cls) for t in cls]
    assert all(sum(v for p,v in omega.items() if i in p)==7+2*a[i] for i in range(8))
    return a,(72-sum(omega.values()))//2
def norm_quota(R):
    a,r=geometry(R);out={}
    ps={'A':[88]+[85]*7,'B':[87,86]+[85]*6,'C':[86]*3+[85]*5}
    for key,lst in ps.items():
        rows=[]
        for e in sorted(set(permutations(lst))):
            limits=[]
            for b,role in zip(e,a,strict=True):
                limits.append([z for z in range(r+1) if 0<=8*b-635-role-z<=170 and (8*b-635-role-z)%5==0])
            # Sum of nonnegative losses is R and each unit belongs to a pair of distinct fixed axes.
            # Any integer vector under these sum and maximum bounds is a degree sequence of a loopless multigraph.
            ways=[((),0)]
            for ds in limits:ways=[(w+(z,),v+z) for w,v in ways for z in ds if v+z<=2*r]
            exact=[w for w,s in ways if s==2*r]
            if exact:rows.append(dict(sizes=e,allocations=exact))
        out[key]=dict(axis_assignments=len(rows),quota_vectors=sum(len(row['allocations']) for row in rows),
                      projections=[sorted({row['sizes'][k] for row in rows}) for k in range(8)])
    return dict(labels=a,loss=r,frontier=out)
def main():
    tick=time.process_time();f=HERE.parents[2]/'verification/q8_odd_square_682.json'
    E=json.loads(f.read_bytes())['edges'];rng=random.Random(650466)
    tests={'published682':physical(E),'subset500':physical(rng.sample(E,500))}
    for key,roots in ROOTS.items():
        edges=[(x,x^1<<i) for x in roots for i in range(8)]
        tests['bare'+key]=physical(edges)
    tests['one-square']=physical([(0,1),(0,2),(1,3),(2,3)])
    assert tests['one-square']['squares']==1
    if (HERE/'control.edges').exists():
        edges=[tuple(map(int,s.split())) for s in (HERE/'control.edges').read_text().splitlines()]
        tests['constructed']=physical(edges)
    data={k:norm_quota(r) for k,r in ROOTS.items()}
    assert not any(t['axis_assignments'] for t in data['466']['frontier'].values())
    assert not data['448']['frontier']['C']['axis_assignments']
    assert data['446']['frontier']['C']['projections'][0]==[86]
    return dict(physical=tests,projection=data,input_sha256=hashlib.sha256(f.read_bytes()).hexdigest()),round(time.process_time()-tick,4)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');a=p.parse_args()
    d,dt=main();d=json.loads(json.dumps(d));f=HERE/'checked.json'
    if a.record:f.write_text(json.dumps(dict(checked=d,cpu_s=dt),indent=1)+'\n')
    else:assert d==json.loads(f.read_bytes())['checked']
    print({k:{p:q['axis_assignments'] for p,q in r['frontier'].items()} for k,r in d['projection'].items()},dt)
