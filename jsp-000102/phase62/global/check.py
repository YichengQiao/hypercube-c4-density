"""Verify the new two-shore screen two ways and compare all advertised nested domains."""
import argparse, hashlib, json, time
from pathlib import Path
from math import lcm
from fractions import Fraction
import numpy as np
from shore import baseline, OLD
from aggregate import price
HERE=Path(__file__).resolve().parent

def physical(E):
    E={tuple(sorted(e)) for e in E}
    d=[sum(tuple(sorted((v,v^(1<<i)))) in E for i in range(8)) for v in range(256)]
    h=[[x for x in range(256) if x.bit_count()%2==b and d[x]==8] for b in range(2)]
    m=sum((x^(1<<i)) in h[1] for x in h[0] for i in range(8))
    squares=sum(all(tuple(sorted(q)) in E for q in [(x,x^a),(x,x^b),(x^a,x^a^b),(x^b,x^a^b)])
                for i in range(8) for j in range(i) for a,b in [(1<<i,1<<j)] for x in range(256) if not x&(a|b))
    if squares:return [len(E),squares]
    deficits=[]
    for b in range(2):
        opposite=sorted(d[x] for x in range(256) if x.bit_count()%2!=b)
        ns=[x^(1<<i) for x in h[b] for i in range(8)]
        assert len(set(ns))==len(ns)
        for x in h[b]:assert sum(d[x^(1<<i)] for i in range(8))<=36
        assert sum(opposite[:8*len(h[b])])<=36*len(h[b])
        z=sum(max(0,5-d[y]) for y in ns)
        assert z>=4*len(h[b])+3*m;deficits.append(z)
    return [len(E),0,*map(len,h),m,*deficits]

def controls():
    # Restrict the regular tournament on nine labels to eight.
    eq=[(0,1<<i) for i in range(8)]
    for i in range(8):
        for j in range(i):
            left=i if ((j-i)%9)<=4 else j
            eq.append((1<<left,(1<<i)|(1<<j)))
    assert physical(eq)==[36,0,1,0,0,4,0]
    bad=[(0,1),(0,2),(1,3),(2,3)]
    assert physical(bad)==[4,1]
    known=HERE.parents[2]/'verification/q8_odd_square_682.json'
    blob=known.read_bytes();assert hashlib.sha256(blob).hexdigest()=='edb710f7fb007d703cf6154966ffd2b615907097433945ebfa8701fa1239e70d'
    return dict(sharp=physical(eq),full_square=physical(bad),known_682=physical(json.loads(blob)['edges']))

def go():
    P,B,coef,base=baseline();N=np.array(P,dtype=np.int64);h=N[:,8];Q=N@[((d-5)*(d-6))//2 for d in range(9)]
    H=h[:,None]+h[None,:];m1=(h[:,None]*h[None,:]>0)
    old=B&(Q[:,None]+Q[None,:]>=7*H)
    lower=np.ones_like(B);dual=np.ones_like(B)
    for f in sorted(set(h)):
        mn=np.array([sum(sorted(d for d,n in enumerate(p) for _ in range(n))[:8*f]) for p in P])
        opt=np.maximum.reduce([8*f*t-N@[max(t-d,0) for d in range(9)] for t in range(9)])
        assert np.array_equal(mn,opt)
        lower &= (h[:,None]!=f)|(mn[None,:]<=36*f)
    K=B&lower&lower.T
    assert np.all(~K|old)
    # Distinct second check, from the positive-part Lagrangian support.
    for t in range(9):
        v=N@[max(t-d,0) for d in range(9)]
        dual&=(8*t-36)*h[:,None]<=v[None,:]
    assert np.array_equal(K,B&dual&dual.T)
    fmin=lambda mask:[int(mask[H==k].sum()) for k in range(7)]
    coeffs=tuple(map(str,price()['aggregates']))
    z=Fraction(coeffs[-1]);D=64512000000000
    margin=[sum(a*b for a,b in zip(coef,p)) for p in P];dd=lcm(*(t.denominator for t in margin))
    num=np.array([int(t*dd) for t in margin],dtype=np.int64); cut=2*dd*(base-z/(1120*D))
    cmin=-(-cut.numerator//cut.denominator)
    assert int(B.sum())==int((B&(num[:,None]+num[None,:]>=cmin)).sum())
    def digest(mask):return hashlib.sha256(np.packbits(mask.ravel(order='C'),bitorder='little').tobytes()).hexdigest()
    a=H==3
    deps=[(p.name,hashlib.sha256(p.read_bytes()).hexdigest()) for p in [OLD/q for q in
            ['profile683.py','profiles.json','q4.json','facets.json','planes.json','star-planes.json']]]
    return dict(dependencies=deps,profiles=len(P),stage9=fmin(B),stage33_with_9=fmin(old),two_shore=fmin(K),
      signatures=[digest(x) for x in [B,old,K]],max_full=int(H[K].max()),scanned=int(B.sum()),
      surviving=int(K.sum()),removed_from_prior_joint=int((old&~K).sum()),single_sides=int(K.any(axis=1).sum()),
      three_full_old_with_adjacent=int((B&m1&a&(Q[:,None]+Q[None,:]>=7*H+6)).sum()),
      three_full_same_parity=int((a&K&~m1).sum()),three_full_leaf_hist=[int((a&K&(N[:,1,None]+N[:,1][None,:]==t)).sum()) for t in range(3)],
      A_raw_score_bounds=list(coeffs),new_profiles_from_Q5_scalar=0,controls=controls())

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');arg=ap.parse_args()
    st=time.process_time();data=json.loads(json.dumps(go()));cost=time.process_time()-st;f=HERE/'check.json'
    if arg.record:f.write_text(json.dumps(dict(checked=data,cpu_seconds=round(cost,3)),indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==data
    print(data['two_shore'],data['surviving'],data['removed_from_prior_joint'],'CPU',round(cost,3))
