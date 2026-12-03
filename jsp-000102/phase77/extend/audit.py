"""Separate checker using NumPy-free integer interval arithmetic and signed rows."""
import gzip, json, hashlib, time
from pathlib import Path
if not __debug__:raise RuntimeError('do not disable assertions')
start=time.process_time()
D=Path(__file__).resolve().parent
b=bytes.fromhex((D/'source.txt').read_text().split()[-1])
assert len(b)==128
E=[]
for d in range(7):
    for y in range(128):
        x=y^(1<<d)
        if x<y:E.append((x,y))
ix={e:i for i,e in enumerate(E)}
assert len(ix)==448
H=[(x,y) for x,y in E if b[x]&(x^y)]
assert H==[(x,y) for x,y in E if b[y]&(x^y)] and len(H)==298
cross={x for x,v in enumerate(b) if v>=128}
assert len(cross)==86
def tt(es):
    return sum(x in cross and y in cross for x,y in es)
score=4*len(H)+2*len(cross)+tt(E)-2*tt(H)
assert score==1366
# Encode all constraints in the opposite orientation: a dot x >= rhs.
rows=[([-1-i for i in (ix[x,y],448+x,448+y)],-2) for x,y in H]
for i in range(7):
    for j in range(i+1,7):
        u,v=1<<i,1<<j
        for x in range(128):
            if x&(u|v):continue
            es=[(x,x+u),(x,x+v),(x+u,x+u+v),(x+v,x+u+v)]
            assert not all(e in H for e in es)
            rows.append(([-ix[e]-1 for e in es],-3))
assert len(rows)==970
rows.append((list(range(1,577)),385))
criteria=[]
def prove(t,R,k):
    global leaves
    if len(t)==4:
        _,q,lo,hi=t
        assert isinstance(q,int) and 0<=q<576
        prove(lo,R+[([-q-1],0)],k)
        prove(hi,R+[([q+1],1)],k)
    else:
        _,qs=t;B=10**6
        c=[0]*448+[B*(-1 if x in cross else 1) for x in range(128)]
        ub=(k-86)*B
        for a,p in qs:
            assert type(p)==int and p>=0 and 0<=a<len(R)
            terms,rhs=R[a];ub-=rhs*p
            for j in terms:c[abs(j)-1]+=(-p if j>0 else p)
        # Strict contradiction with the upper bound k on edit count.
        assert sum(y for y in c if y<0)>ub
        leaves+=1
for d in range(-1,8):
    R=rows[:]
    goal=9
    if d>=0:
        goal=12 if d==7 else 11
        for j in range(8):
            cost=(88 if j==d else 85)-sum((x^y)==(1<<j) for x,y in H)
            terms=[i+1 for i,(x,y) in enumerate(E) if (x^y)==(1<<j)] if j<7 else list(range(449,577))
            R.extend([([-i for i in terms],-cost),(terms,cost)])
    leaves=0
    src=(D/f"case{d}.json.gz").read_bytes()
    prove(json.loads(gzip.decompress(src)),R,goal)
    criteria.append([d,goal,leaves,hashlib.sha256(src).hexdigest()])
print(json.dumps(dict(shore_sha256=hashlib.sha256(b).hexdigest(),
    weighted_score=score,checked=criteria,cpu_seconds=time.process_time()-start),indent=2))
