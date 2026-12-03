"""Reconstruct all AB forced sites with independent augmenting-path matching."""
from pathlib import Path
from functools import cache
import json,gzip,hashlib
D=Path(__file__).resolve().parent
DATA=D.parent/'j42/sites.json.gz'
def lo(d,t):
    return t%(1<<d)+(t>>d<<(d+1))
@cache
def forces(a,b):
    adj=[[]for _ in range(32)]
    for d in range(5):
        for t in range(16):
            if not (a[d]&b[d])>>t&1:continue
            x=lo(d,t);y=x+(1<<d)
            if x.bit_count()%2:x,y=y,x
            adj[x].append(y)
    def match(avoid):
        dest={}
        def dfs(x,seen):
            if x in seen:return False
            seen.add(x)
            for y in adj[x]:
                if y!=avoid and (y not in dest or dfs(dest[y],seen)):
                    dest[y]=x
                    return True
            return False
        for x in range(31,-1,-1):
            if x!=avoid:dfs(x,set())
        assert len(set(dest.values()))==len(dest)
        assert all(y in adj[x]and avoid not in(y,x)for y,x in dest.items())
        ix={(lo(d,t),lo(d,t)+2**d):16*d+t for d in range(5)for t in range(16)}
        word=tuple(sorted(ix[tuple(sorted((x,y)))]for x,y in dest.items()))
        return word,(set(range(32))-set(dest)-set(dest.values()))
    k=len(match(-1)[0]);pool={}
    for x in range(32):
        w,v=match(x)
        if len(w)==k:pool[w]=v
    free=set.union(*pool.values())
    todo=free.copy();cover=[]
    while todo:
        key=min(pool,key=lambda w:(-len(todo&pool[w]),w))
        todo-=pool[key]
        cover.append(key)
    return k,sum(1<<x for x in free),cover
def generate():
    lines=[];ties=0;proof=[]
    for row,h,ac,target,cost in json.loads(gzip.decompress(DATA.read_bytes())):
        assert len(row)==32
        g=row[2:]
        nums,ab,cover=zip(*(forces(tuple(g[a:a+5]),tuple(g[a+10:a+15]))for a in (0,5)))
        proof.extend(';'.join(' '.join(map(str,p))for p in batch)for batch in cover)
        assert sum(nums)+63==target and sum(nums)==sum(t.bit_count()for t in g[10:20])-86
        allow=[];cap=[]
        for x in range(32):
            i,j=[bool((h|t)>>x&1)for t in row[:2]]
            u,v=[bool((a&b)>>x&1)for a,b in zip(ab,ac)]
            top=min(2+i+j,4-u-v)
            cap.append(top)
            allow.append([t for t in range(16)if t.bit_count()==top and all(
                cond or t&bits!=bits for cond,bits in [(i,3),(j,12),(not u,5),(not v,10)])])
        assert sum(cap)==cost<=target
        witness=(0,0)
        if cost==target:
            ties+=1
            conflicts=[]
            for d in range(5):
                if sum(w.bit_count()for w in g[d::5])!=65:continue
                for t in range(16):
                    x=lo(d,t);y=x+2**d
                    need=1+(h>>x&1)+(h>>y&1)
                    bond=sum(2**s for s in range(4)if g[10+5*s+d]>>t&1)
                    valid=any(z.bit_count()>=need and not (a&b&bond&(z+z*4))
                              for z in range(4)for a in allow[x]for b in allow[y])
                    if not valid:conflicts.append((d,t))
            assert conflicts
            witness=conflicts[0]
        lines.append(' '.join(map(str,[h,*row[:2],*nums,*ab,*ac,*witness,2*len(lines),*g])))
    assert len(lines)==448 and ties==8
    return ('\n'.join(lines)+'\n').encode(), ('\n'.join(proof)+'\n').encode()
if __name__=='__main__':
    import sys
    for name,b in zip(('rows.txt','matches.txt'),generate()):
        (Path(sys.argv[1])/name).write_bytes(b)
