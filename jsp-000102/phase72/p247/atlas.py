"""Isometry classes of all near facets in the fixed charts. The heavy axis is distinguished."""
from maxima import *
import itertools
def build():
    lookup={e:k for k,e in enumerate(bonds)}
    geo=[]
    for x in range(128):
        for i in range(7):
            for j in range(i):
                a,b=1<<i,1<<j
                if x&(a|b):continue
                edges=[(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)]
                geo.append((sum(1<<lookup[e]for e in edges if e[1]-e[0]!=64),
                            sum(1<<z for z,y in edges if y-z==64)))
    assert len(geo)==672 and len(set(geo))==672
    result=[];summary=collections.Counter();distinct=set()
    halves=[sum(2**i for i,e in enumerate(bonds)if e[0]//64==b)for b in [0,1]]
    for idx,h,q in inputs():
        assert q==sorted(q)
        pts=[x for x in range(64)if h>>x&1]
        perms=[]
        for p in itertools.permutations(range(6)):
            if list(q[j]for j in p)!=q:continue
            s=[sum((x>>j&1)<<k for k,j in enumerate(p)) for x in range(64)]
            for t in range(64):assert (tuple(q),sum(1<<(s[z]^t)for z in pts))not in distinct
            for x in pts:
                t=x^s[pts[0]]
                if not all(h>>(s[y]^t)&1 for y in pts):continue
                for flip in [0,64]:
                    a=[(s[z%64]^(z&64)^t^flip)for z in range(128)]
                    perms.append(tuple(lookup[tuple(sorted((a[z],a[y])))]for z,y in bonds))
        reg=read(D/f'chart-{idx}.json.gz')['checked']
        remaining={int(w,16)for w in reg['words']}
        assert len(remaining)==len(reg['words'])
        reps=[];total=0;size=0
        while remaining:
            v=min(remaining)
            assert v.bit_count()in(247,248)
            d=[(g&v).bit_count()-t for g,t in zip(cols,q)]
            assert all(x>=0 for x in d)
            chosen=[i for i in range(384)if v>>i&1]
            fixed=[];orbit=set()
            for p in perms:
                m=sum(1<<p[i] for i in chosen);orbit.add(m)
                if m==v:fixed.append(p)
            assert orbit<=remaining and len(perms)==len(fixed)*len(orbit)
            remaining-=orbit
            nonadd=0;sqs=0;by=[0,0,0]
            split=[(v&mask).bit_count()for mask in halves]
            assert sorted(split)==[v.bit_count()-124,124]
            for e,c in geo:
                un=e&~v;absent=un.bit_count()+(c&h).bit_count()
                assert absent>0
                if absent==1:nonadd|=un
                if absent%2==0:
                    sqs+=1
                    by[2 if c else int(bool(e&halves[1]))]+=1
            assert v|nonadd == (1<<384)-1
            if sum(d):
                assert sqs==0
                opts={i for i in chosen if cols[d.index(1)]>>i&1};dels=[]
                while opts:
                    k=min(opts);grp={p[k]for p in fixed}
                    assert grp<=opts;opts-=grp;dels.append([k,len(grp)])
            else:dels=[[-1,1]]
            reps.append([hex(v),len(orbit),dels])
            key=(5,0,1)if sum(d)else (by[split.index(123)],by[split.index(124)],by[2])
            summary[key]+=len(dels)
            size+=len(dels);total+=len(orbit)*sum(r[1]for r in dels)
        result.append(dict(id=idx,h=hex(h),q=q,automorphisms=len(perms),reps=reps,size=size,raw=total))
        distinct.add((tuple(q),h))
    assert len(result)==20
    print('Fully labelled with specified axis',sum(92160*r['raw']//r['automorphisms'] for r in result))
    print('Even squares by sheet 123,124 and vertical',summary)
    return result
if __name__=='__main__':
    u=cpu();r=build()
    p=D/'atlas.json.gz'
    if '--record'in sys.argv:p.write_bytes(gzip.compress(json.dumps(dict(checked=r,cpu_s=round(cpu()-u,3))).encode(),mtime=0))
    else:assert read(p)['checked']==r
    total=collections.Counter()
    for c in r:
        z=collections.Counter({k:c[k]for k in ['raw','size']})
        for w,n,_ in c['reps']:
            size=int(w,16).bit_count()
            z['max'+str(size)]+=n;z['classes'+str(size)]+=1
        total.update(z)
        print(c['id'],z)
    print(total,round(cpu()-u,3))
