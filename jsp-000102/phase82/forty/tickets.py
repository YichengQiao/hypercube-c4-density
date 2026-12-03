"""Audit any matching tickets by testing each potential join individually."""
from replay import *
import struct
sys.path.insert(0,str(D))
from tail import physical,matching
def bound(x):
    g,f=x
    U=set(range(64))
    H={u for u in U if not g[0]>>u&1}
    assert len(H)==51 and sum(1<<((u&31)+32*(1-u.bit_count()%2)) for u in H)==f[0]
    N=[physical(g[1:7]),physical(g[7:])]
    X,Y=F=[physical(f[1:7],True),physical(f[7:],True)]
    def ok():
        for seed in (0,63,48,12,22):
            a,A=matching(X&N[0],U,seed);b,B=matching(Y&N[1],U,seed)
            if a+b>43:return False
            Z=U-(A&B&H)
            if 43-a-b+len(Z)-matching(X&Y,Z)[0]<37:return False
        return True
    if not ok():return ['initial']
    R={(x,x+64)for x in H}
    for s,G in enumerate(N):
        R.update((x+s*64,y+s*64)for x,y in G)
    limits=[];pools=[]
    for t,need in [(16,38),(32,40)]:
        L={v for v in range(128)if not v&t}
        current={v for v in L if (v,v+t)in R}
        if len(current)==need:continue
        C={(u,v)for u,v in R if u in L and v in L and (u+t,v+t)in R}
        L-=current
        for u,v in C:
            if u in current:L.discard(v)
            if v in current:L.discard(u)
        for v in sorted(L):
            i=v//64;e=(v%64,v%64+t)
            if e not in F[i]:continue
            N[i].add(e)
            if not ok():L.remove(v)
            N[i].remove(e)
        top=len(current)+len(L)-matching(C,L)[0]
        limits.append([need,top])
        if top<need:return limits
        neighbors={v:set() for v in L}
        for a,b in C:
            if a in L and b in L:neighbors[a].add(b);neighbors[b].add(a)
        P={x for x in L if (x%64,x%64+t) in F[x//64]}
        pools.append((L,P,neighbors,C,need-len(current),t))
    nodes=0
    def go(ls,nums):
        nonlocal nodes
        nodes+=1
        for k,L in enumerate(ls):
            if len(L)-matching(pools[k][3],L)[0]<nums[k]:return False
        alt=[(len(pools[k][2][x]&L),k,x)for k,L in enumerate(ls) for x in L&pools[k][1] if nums[k]>0]
        if not alt:return True
        _,k,v=min(alt)
        new=ls[:];new[k]=ls[k]-{v}
        if go(new,nums):return True
        edge=(v%64,v%64+pools[k][-1])
        N[v//64].add(edge)
        new[k]=new[k]-pools[k][2][v]
        target=nums[:];target[k]-=1
        res=ok()and go(new,target)
        N[v//64].remove(edge)
        return res
    pending=go([p[0]for p in pools],[p[4]for p in pools])
    return limits+[['pending'if pending else 'nodes',nodes]]
def fast(rows,d):
    exe=d/'terminal'
    if not exe.is_file():
        sp.run(['g++','-O3','-march=native','-std=c++20',here/'terminal.cpp','-o',exe],check=True)
    words=''.join(' '.join(map(str,z[2]+z[3]))+'\n' for z in rows)
    return [json.loads(x)for x in sp.check_output([exe],input=words.encode()).splitlines()]
def extract(d,k,r):
    out=[]
    for i,g in enumerate(r['far']):
        if g and g['log']:
            with (d/('p'+k+str(i))).open('rb')as f:
                for a,b in g['log']:
                    index=int(b.split()[1]);f.seek(index*56)
                    near=list(struct.unpack('<Q12I',f.read(56)))
                    far=list(map(int,a.split()[1:]))
                    out.append([i,index,near,far])
    for row,v in zip(out,fast(out,d),strict=True):row.append(v)
    return out
