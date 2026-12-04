"""Independent physical comparison at distinguished deletion 01 and transverse axes 1 and 2."""
from forms import forms
from itertools import combinations,permutations,product
from collections import defaultdict,Counter
import time,sys,hashlib,json
from pathlib import Path
I=range(128)
def pack(m,a,f):
    return (tuple(sorted(m)),tuple(sorted(a)),tuple(sorted(f)))
def images():
    X={}
    for m,a,h,b in forms():
        ids=set(sum(m+a+tuple(b),()))
        used=max(ids).bit_length()
        for u,v,w in product(range(2),permutations((1,2)),permutations((3,4,5,6),used-3)):
            q=(0,)+v+w
            lut={x:u^sum((x>>j&1)<<t for j,t in enumerate(q))for x in ids}
            def move(arr):return [tuple(sorted((lut[z],lut[y])))for z,y in arr]
            X[pack(move(m),move(a),move(b))]=len(h)
    return X
def raw():
    # Enumerate actual vertex pairs and graph squares without using forms.square or norm.
    N=[{y for y in I if(x^y).bit_count()==1}for x in I]
    D=set()
    for x in I:
        for y,z in combinations(sorted(t for t in N[x] if t>x),2):
            for w in N[y]&N[z]:
                if w>x:
                    vertices=[x,y,z,w]
                    D.add(frozenset((s,t)for s,t in combinations(sorted(vertices),2) if t in N[s]))
    E=defaultdict(set)
    for d in D:
        for e in d:E[e].add(d)
    assert len(D)==672 and len(E)==448
    e=(0,1)
    a,b=[next(d for d in E[e] if (0,t)in d)for t in(2,4)]
    Y={}
    # Every unordered pair of other removals, including all choices of unused axes.
    edges=sorted(E.keys()-a-b)
    for p,q in product(a-{e},b-{e}):
        A={p,q}
        hit=E[p]|E[q]
        options={i:E[i]&hit for i in edges}
        for j,k in combinations(edges,2):
            if len(options[j])+len(options[k])<2:continue
            m={e,j,k}
            if not options[j] and not set(j)&set(e+k):continue
            if not options[k] and not set(k)&set(e+j):continue
            opt=[x for x in options[j]|options[k]if len(x&m)==1]
            for n in range(2,len(opt)+1):
                for v in combinations(opt,n):
                    f={a,b,*v}
                    # A deletion receiving no blocker must meet another removal,
                    # unless it was retained in the overcover via cofaciality to A.
                    full=set().union(*f)|m
                    forced=set().union(*(E[x]for x in full))
                    if any(z<=full and z not in f for z in forced):continue
                    Y[pack(m,A,full-m)]=len(f)
    return Y
def run():
    if not __debug__:raise ValueError
    a=images();b=raw()
    assert a==b,(len(a),len(b),next(iter(b.keys()-a.keys()),None))
    out=dict(normalized=Counter(len(h)for m,A,h,w in forms()),labelled=Counter(a.values()),
          sha=hashlib.sha256(json.dumps(sorted(a.items())).encode()).hexdigest())
    f=Path(__file__).with_suffix('.json')
    s=json.dumps(out,sort_keys=True,indent=1)+'\n'
    if '--record'in sys.argv:
        assert not f.exists()
        f.write_text(s)
    else:assert s==f.read_text()
    print(out,'CPU',time.process_time())
if __name__=='__main__':run()
