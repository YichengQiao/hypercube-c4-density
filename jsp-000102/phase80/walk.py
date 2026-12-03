"""Preserve 598 horizontal edges. Optimize the joins."""
from pathlib import Path
import random,sys,time,hashlib,json
from collections import Counter
D=Path(__file__).resolve().parent
rng=random.Random(683)
def flip(e,b):
    return tuple(sorted(x^b for x in e))
def match(G):
    F=sorted(e for e in G if e[0]<128 and flip(e,128) in G)
    A={}
    for x,y in F:
        if x.bit_count()%2:x,y=y,x
        A.setdefault(x,[]).append(y)
    left={}
    def add(x,seen):
        for y in A[x]:
            if y not in seen:
                seen.add(y)
                if y not in left or add(left[y],seen):
                    left[y]=x;return True
        return False
    for x in A:add(x,set())
    R=set(A)-set(left.values())
    L=list(R);C=set()
    for x in L:
        for y in A[x]:
            C.add(y)
            if left[y] not in R:
                R.add(left[y]);L.append(left[y])
    C|=set(A)-R
    assert len(C)==len(left) and all(x in C or y in C for x,y in F)
    return set(range(128))-C

def run():
    st=time.process_time()
    bits=[1<<i for i in range(7)]
    E={(x,x+b)for b in bits for x in range(256)if not x&b}
    G0=E&{tuple(map(int,r.split()))for r in (D.parent/'phase76/outside/best.edges').read_text().splitlines()}
    assert sorted(Counter(y-x for x,y in G0).values())==[85]*6+[88]
    faces={}
    for e in E:
        x,y=e
        faces[e]=[(flip(e,b),tuple(sorted((x,x^b))),tuple(sorted((y,y^b))))for b in bits if b!=y-x]
    visited=set();hist=Counter();G=G0;score=84
    stars=[set(e for e in E if x in e)for x in range(256)]
    inA=0
    for step in range(4000):
        if step%40==0:G=G0;score=84
        Q=[]
        for e in sorted(E-G):
            # Two distinct blockers cannot be hit by one removal.
            B=[p for p,q,r in faces[e] if p in G and q in G and r in G]
            if len(B)==1:Q.append((e,B[0]))
            if not B:Q.extend((e,f)for f in sorted(G)if e[1]-e[0]==f[1]-f[0])
        C=[set(rows)for rows in Q]
        deg=[len(t&G)for t in stars]
        for x,y in sorted(G):
            if deg[x]+deg[y]!=8:continue
            t=stars[x]^stars[y];Z=G^t
            if all(not any(p in Z and q in Z and r in Z for p,q,r in faces[e])for e in t-G):
                C.append(t)
        if not C:break
        if step%4==0:
            counts=Counter(y-x for x,y in G)
            def penalty(t):
                cur=counts.copy()
                for e in t:cur[e[1]-e[0]]+= -1 if e in G else 1
                return sum(abs(a-b)for a,b in zip(sorted(cur.values()),[85]*6+[88]))
            z=min(map(penalty,C))
            C=[t for t in C if penalty(t)==z]
        H=G^rng.choice(C)
        assert len(H)==598
        key=hashlib.sha256(str(sorted(H)).encode()).digest()
        Z=match(H)
        if key not in visited:
            inA+=sorted(Counter(y-x for x,y in H).values())==[85]*6+[88]
            visited.add(key);hist[len(Z)]+=1
        if len(Z)>=85:
            T=sorted(H|{(x,x+128)for x in sorted(Z)[:85]})
            (D/'walk.edges').write_text(''.join(f'{a} {b}\n'for a,b in T))
            assert len(T)==683
            break
        if len(Z)>=score or rng.random()<0.32:G=H;score=len(Z)
    stats=dict(A=inA,initial=len(match(G0)),distinct=len(visited),counts={str(a):b for a,b in sorted(hist.items())},
               sha=hashlib.sha256(b''.join(sorted(visited))).hexdigest())
    obj=dict(stats=stats,cpu_s=time.process_time()-st)
    print(obj)
    path=D/'walk.json'
    if '--record'in sys.argv:path.write_text(json.dumps(obj,indent=2)+'\n')
    else:assert json.loads(path.read_text())['stats']==stats
if __name__=='__main__':run()
