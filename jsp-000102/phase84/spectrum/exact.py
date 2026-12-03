"""Enumerate 37 independent sites in the intersection of two actual sheets."""
from prism import *
import struct
def edges(r):
    out=set()
    for i,m in enumerate(r):
        while m:
            v=m&-m;m-=v;x=v.bit_length()-1;y=x+((x>>i)<<i)
            out.add((y,y+2**i))
    return out
def exact(r):
    common=edges(r[:6])&edges(r[6:]);adj=[set()for _ in range(64)]
    for a,b in common:adj[a].add(b);adj[b].add(a)
    m={}
    def dfs(x,seen):
        for y in sorted(adj[x]):
            if y in seen:continue
            seen.add(y)
            if y not in m or dfs(m[y],seen):m[y]=x;return True
    for x in range(64):
        if x.bit_count()%2==0:dfs(x,set())
    assert len(m)==27
    m.update({x:y for y,x in m.items()})
    def go(take,rem,pool):
        while pool:
            x=pool.pop()
            if x in take:continue
            if x not in rem:return
            take.add(x);rem.remove(x)
            for y in adj[x]:
                if y in take or y not in m:return
                if y in rem:rem.remove(y);pool.add(m[y])
        if not rem:
            assert len(take)==37 and all(a not in take or b not in take for a,b in common)
            yield sum(1<<x for x in take)
        else:
            x=min(rem)
            for j in [x,m[x]]:yield from go(set(take),set(rem),{j})
    yield from go(set(),set(range(64)),set(range(64))-m.keys())
def run(d):
    cases={}
    for k in [1,3,4,5,6,8,9]:
        f=d/f'f{k}';assert cores.seal(f)==json.loads((here/f'reverse{k}.json').read_bytes())['checked']['sha']
        ans=[]
        for r in struct.iter_unpack('<12I',f.read_bytes()):
            z=sorted(exact(r));assert z and len(z)==len(set(z))
            ans.append([list(r),z])
        cases[str(k)]=ans
        print(k,len(ans),sum(len(x)for _,x in ans))
    f=here/'exact.json.gz'
    if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(cases).encode(),mtime=0))
    else:assert cases==json.load(gzip.open(f))
if __name__=='__main__':run(Path(sys.argv[1]))
