"""Preflight weighted one-shore bound."""
from pathlib import Path
from collections import Counter
J=Path(__file__).resolve().parents[1]
x=Counter();high=[];pool=set()
for path in J.glob('phase*/**/*.edges'):
    try:h={tuple(sorted(map(int,row.split())))for row in path.read_text().splitlines()}
    except:continue
    if not 673<=len(h)<=683 or any(len(a)!=2 for a in h):continue
    if not all(0<=u<v<256 and (u^v).bit_count()==1 for u,v in h):continue
    for k in range(8):
        s=1<<k
        T={u for u,v in h if v-u==s}
        tt=sum(1 for u in T for a in range(8) if (v:=u^(1<<a))>u and v in T)
        for d in [0,s]:
            H={(u^d,v^d) for u,v in h if u&s==d and v&s==d}
            val=4*len(H)+2*len(T)+tt-2*sum(u in T and v in T for u,v in H)
            if len(H)<288 or any((u,z) in H and (v,v+(z-u)) in H and (z,z+v-u)in H for u,v in H for a in range(8) if (z:=u^(1<<a))>v):continue
            def i(u):return (u%s)+(u//(2*s))*s
            B=[0]*128
            for u,v in H:
                B[i(u)]|=i(u)^i(v);B[i(v)]|=i(u)^i(v)
            for u in T:B[i(u)]|=128
            pool.add(bytes(B))
            x[val]+=1
            if val>=1366:high.append((val,path.relative_to(J).as_posix(),k,d,len(h),len(H),len(T),tt))
print(sorted(x.items())[-15:]);print(sorted(high,reverse=True)[:8])
print(len(pool))
(J.parent/'.publication-work'/'start77.bin').write_bytes(b''.join(sorted(pool)))
