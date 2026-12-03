"""Physical stabilizers and the 324-to-39 partition, without importing the SAT encoder."""
from layout302 import *
def stats(save):
    t0=cpu();_,gs,_=inputs();src=json.loads(gzip.decompress((P/'sharp302-open.json.gz').read_bytes()))
    allrows={i:{h for j,h,*_ in src if j==i} for i in sorted({r[0] for r in src})}
    actual=[]
    flip_masks=[sum(1<<k for k in range(64) if k>>j&1==0) for j in range(6)]
    def translated(w,t):
        for j in range(6):
            if t>>j&1:
                q=1<<j;m=flip_masks[j];w=((w&m)<<q)|((w>>q)&m)
        return w
    def minus(x,k):return (x&((1<<k)-1))|((x>>(k+1))<<k)
    for i,hs in allrows.items():
        g=gs[i];stab=[]
        # A word orbit is labelled relative to the normalized 302 graph. A permutation
        # consistent with the distinct degree blocks (42,46,38) can be combined with
        # any of 128 translations. Check the complete transformed physical direction words.
        for a in permutations(range(3)):
            for b in permutations(range(3,6)):
                p=a+b+(6,);vmap=[clabel(v,p) for v in range(128)]
                word=[0]*7
                for k in range(7):
                    u=g[k]
                    while u:
                        z=(u&-u).bit_length()-1;u&=u-1
                        x=E7[64*k+z][0]
                        word[p[k]]|=1<<minus(vmap[x],p[k])
                for t in range(128):
                    if all(translated(word[k],minus(t,k))==g[k] for k in (6,0,1,2,3,4,5)):
                        stab.append(tuple(vmap[v]^(t&63) for v in range(64)))
        unseen=hs.copy()
        while unseen:
            rep=min(unseen);coords=[x for x in range(64) if rep>>x&1]
            orbit={sum(1<<p[v] for v in coords) for p in stab}
            assert orbit<=unseen and len(stab)%len(orbit)==0
            unseen-=orbit;actual.append((i,rep,len(orbit)))
    rows=json.loads((P/'terminal/run-0-39-12000.json').read_bytes())
    expected=[(r[1],int(r[2],16),r[3]) for r in rows]
    assert actual==expected and sum(z for _,_,z in actual)==324
    types=Counter(v for _,_,v in actual)
    out=dict(workers=len(allrows),input=len(src),classes=len(actual),spectrum=dict(sorted(types.items())),
        sorted_rows_sha256=sha256(json.dumps(actual,separators=(',',':')).encode()).hexdigest())
    cost=dict(cpu_s=round(cpu()-t0,4),peak_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    finish('stabilize302',out,cost,save);print(out,cost)
if __name__=='__main__':stats("--record" in sys.argv)
