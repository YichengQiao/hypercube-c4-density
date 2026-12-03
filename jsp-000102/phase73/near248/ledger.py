from collect import *
import itertools
def canonical(h,v):
    points=[x for x in range(64)if h>>x&1];assert len(points)==13
    shift=sum(1<<j for j in range(6)if sum(x>>j&1 for x in points)>6)
    pts=[x^shift for x in points]
    color=[sum(16**x.bit_count()for x in pts if x>>j&1)for j in range(6)]
    bins=[[j for j in range(6)if color[j]==c]for c in sorted(set(color))]
    def key(p):
        x=sum(1<<sum(((x>>j&1)<<i)for i,j in enumerate(p))for x in pts)
        return x,tuple(v[j]for j in p)
    return min(key(sum(z,()))for z in itertools.product(*(itertools.permutations(a)for a in bins)))
def remaining():
    groups=collections.defaultdict(set)
    for m in range(37,42):
        for h,n,*q in read(D/f'near{m}.json.gz')['checked']['rows']:
            assert tuple(q)not in groups[h] and n>0 and min(q)==m and sum(q)==248
            groups[h].add(tuple(q))
    return groups
def run():
    t=cpu()
    incoming=remaining()
    ex=set()
    src=read(J/'phase69/near248/catalogue.json.gz')['checked']['charts']
    for g in src:
        h=int(g['H'],16);q=g['spectrum']
        for x in range(64):
            if h>>x&1:continue
            H,u=canonical(h+2**x,q);assert H&1 and u in incoming[H]
            ex.add((H,u))
    S=[set()for _ in range(5)]
    for h,qs in incoming.items():
        for q in qs:S[min(q)-37].add(h)
    result=dict(masks=len(incoming),quotas=sum(map(len,incoming.values())),masks_at_minimum=list(map(len,S)),
         odd_marginal_masks=sum(any(all(v%2 for v in q)for q in qs)for qs in incoming.values()),
         promotable_masks=len({h for h,q in ex}),promotable_charts=[[h,*v]for h,v in sorted(ex)])
    # Real positive controls in original frames, even and odd.
    for name in ['q7.edges','mixed.edges']:
        from find import audit
        c=audit((D/name).read_bytes())
        h,q=canonical(sum(1<<x for x in c['holes']),c['columns'][:6])
        assert q in incoming[h] and min(c['blocks'])>0
    f=D/'ledger.json'
    if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=result,cpu_s=cpu()-t),indent=2)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==result
    print({k:v for k,v in result.items()if k!='promotable_charts'},len(ex),cpu()-t)
if __name__=='__main__':run()
