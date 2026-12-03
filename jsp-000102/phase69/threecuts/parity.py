"""Propagate the parity of each of the four ordinary columns across the eight cells."""
from trial import *
import hashlib
def local():
    rows=json.loads((D.parents[1]/'phase63/nextfaces/high-five.json').read_bytes())
    top=collections.defaultdict(set)
    for n,w,nlab in rows:
        s=[((w>>(16*i))&65535).bit_count() for i in range(5)]
        for z in s:top[n,z].add(sum(p%2 for p in s)-z%2)
    @functools.lru_cache(None)
    def domain(k,e):
        possible=set()
        for a in itertools.combinations_with_replacement(range(min(16,8+k)+1),4):
            if sum(a)!=e or sum(a[-2:])>24:continue
            t=sum(c%2 for c in a)
            if e+16-k>=55 and t not in top[e+16-k,16-k]:continue
            possible.add(t)
        return [p for p in range(16) if p.bit_count() in possible]
    return domain
def pairbank():
    half=[[sum(1<<x for x in range(32) if not x>>(j-(j>d))&1) for d in range(6)] for j in range(6)]
    out=collections.defaultdict(set)
    for n in (131,132):
        gs=json.loads(gzip.decompress((D.parents[1]/f'phase64/census/atlas{n}.json.gz').read_bytes()))['graphs']
        for row in gs:
            r=row[:6];ss=list(map(int.bit_count,r))
            for h,t in enumerate(ss):
                if t not in (24,25):continue
                for j,c in enumerate(ss):
                    if h==j:continue
                    l=half[j];ka=16-(r[h]&l[h]).bit_count();kb=32-t-ka
                    axis=[d for d in range(6) if d not in (h,j)]
                    a=[(r[d]&l[d]).bit_count() for d in axis]
                    b=[ss[d]-num for d,num in zip(axis,a)]
                    x=sum(v%2 for v in a);y=sum(v%2 for v in b);z=sum(ss[d]%2 for d in axis)
                    out[ka,kb,sum(a),sum(b),c].add((x,y,z))
                    out[kb,ka,sum(b),sum(a),c].add((y,x,z))
    return out
def admissible(row,domain,bank):
    key,h,e,joins=row
    values=[domain(t,v) for t,v in zip(h,e)]
    rules=[{} for i in range(8)]
    for d in range(3):
        lo=[x for x in range(8) if not x>>d&1]
        for x,c in zip(lo,joins[d]):
            y=x+2**d;w=e[x]+e[y]+c;k=h[x]+h[y];
            known=bank[h[x],h[y],e[x],e[y],c] if w+32-k>=131 and k in (7,8) else None
            if w!=112 and known is None:continue
            ok=set()
            for a in values[x]:
                for b in values[y]:
                    if w==112 and a!=b:continue
                    if known is not None and (a.bit_count(),b.bit_count(),(a^b).bit_count()) not in known:continue
                    ok.add((a,b))
            if not ok:return False
            values[x]=sorted({a for a,b in ok});values[y]=sorted({b for a,b in ok})
            rules[x][y]=ok;rules[y][x]={(b,a) for a,b in ok}
    order=sorted(range(8),key=lambda i:(len(values[i]),-len(rules[i])))
    chosen=[-1]*8
    def search(depth,need):
        if depth==8:return need==0
        i=order[depth]
        for a in values[i]:
            if depth==7 and a!=need:continue
            if any(chosen[j]!=-1 and (a,chosen[j]) not in allowed for j,allowed in rules[i].items()):continue
            chosen[i]=a
            if search(depth+1,need^a):return True
        chosen[i]=-1;return False
    return search(0,15)
def main():
    t=time.process_time();dom=local();bank=pairbank()
    rows=json.loads(gzip.decompress((D/'base.json.gz').read_bytes()))
    keep=[i for i,r in enumerate(rows) if admissible(r,dom,bank)]
    stat=collections.Counter(tuple(rows[i][0]) for i in keep);ck=dict(ids=keep,groups=[[list(key),stat[tuple(key)]] for key,_ in cases()])
    f=D/'parity.json';cost=round(time.process_time()-t,3)
    if '--record' in sys.argv:f.write_text(json.dumps(dict(checked=ck,seconds=cost),indent=1)+'\n')
    else:assert ck==json.loads(f.read_bytes())['checked']
    print(len(keep),ck['groups'],cost)
if __name__=='__main__':main()
