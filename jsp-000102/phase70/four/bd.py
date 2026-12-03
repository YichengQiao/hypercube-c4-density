import itertools, collections
def match(raw, phys):
    def sig(a,b,c):return min(tuple(sorted(zip(a,b,c))), tuple(sorted(zip(b,a,c))))
    K=collections.defaultdict(set)
    for H,*m in phys:
        a,b,x,y=(tuple(v.bit_count() for v in m[i:i+5]) for i in (0,5,10,15))
        s=sig(a,b,[c+d for c,d in zip(x,y)])
        K[s].add((H,*m[10:]))
    kept=[];cases=collections.Counter(); relevant=set()
    for n,r in enumerate(raw):
        if r[:2]!=[246,246]:continue
        a,b,x,y,d=(r[i:i+5]for i in (2,7,12,17,22))
        terms=[sig(a,b,c)for c in (x,y)if sum(c)>=107]
        assert terms
        if not all(q in K for q in terms):continue
        kept.append(r);cases[sum(a)+sum(b),sum(x),sum(y),sum(d)]+=1
        for t in terms: relevant.update(K[t])
    print(len(kept),len(relevant),cases)
    return kept

