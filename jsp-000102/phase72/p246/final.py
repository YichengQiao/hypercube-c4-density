"""Consolidate complete decisions; audit positive trits directly on the physical seven-cube."""
from summary import *
from witness import domain
special=('two','remain','hard')
def assembled():
    gs,parts,_=load()
    tab={}
    for name in special:
        for c in read(name+'.json.gz'):
            if c['complete']:
                key=tuple(c['id']);assert key not in tab
                tab[key]=c['words']
    assert set(tab)=={(i,d)for i in (3110,3517) for d in range(len(gs[i][1]))}
    return gs,parts,tab
def squares():
    ix={};e=0
    for x in range(64):
        for d in range(6):
            if x>>d&1:continue
            for b in [0,64]:
                ix[x+b,x+b+2**d]=e;e+=1
    for x in range(64):ix[x,x+64]=384+x
    S=[]
    for d,e in itertools.combinations((2**i for i in range(7)),2):
        for x in range(128):
            if x&(d|e):continue
            S.append(sum(1<<ix[p]for p in ((x,x+d),(x,x+e),(x+d,x+d+e),(x+e,x+d+e))))
    assert len(ix)==448 and len(set(S))==672
    return S
def physical(h,words,S):
    assert 0<=h<2**64 and h.bit_count()==12
    for w in words:
        assert 0<=w<2**384 and 246<=w.bit_count()<=248
        missing=(h<<384)+(((1<<384)-1)^w)
        forced=0
        for f in S:
            m=f&missing
            assert m
            if (m&(m-1))==0:forced|=m
        assert missing&((1<<384)-1)&~forced==0
def lowers(v,column):
    z=(v|v>>1)&tone&column
    while z:
        b=z&-z
        yield v-b
        z-=b
def expand(words,quota):
    """Partition exact trits into necessarily terminal and dominated by a larger count word."""
    exact=set();dom=set()
    for w in words:
        d=tuple(a-b for a,b in zip(quotas(w),quota));assert min(d)>=0
        v=ternary(w)
        if not sum(d):exact.add(v);continue
        family={v}
        for k,n in enumerate(d):
            for j in range(n):
                family={t for u in family for t in lowers(u,cols[k])}
        dom.update(family)
    return exact-dom,dom
def family_hash(z):return digest(b''.join(v.to_bytes(48,'little')for v in sorted(z)))
def terminals():
    a=[q for s in ['full','tail']for q in read(s+'.json.gz')['records']if q[1]=='-']
    b=[q for s in ['tri','tri4']+list(special)for q in read(s+'.json.gz')if q['complete']]
    assert len(a)==3000 and len(b)==516+78
    return dict(count=len(a)+len(b),negative_groups=len(a),word_blocks=len(b),
        drat_bytes=sum(q[-1]for q in a)+sum(q['bytes']for q in b),largest_drat=max([q[-1]for q in a]+[q['bytes']for q in b]))
def run():
    t=cpu();gs,parts,tab=assembled();S=squares();profiles=set();pairs=set()
    stats=Counter();subs=[]
    for i,cc in parts.items():
        h,v=gs[i];words=[int(x,16)for x in cc]
        physical(h,words,S)
        for w in words:
            assert w.bit_count()==246
            q=quotas(w);pairs.add((i,v.index(q)));profiles.add(tuple(sorted(q)))
        stats['regular']+=len(words)
    for (i,d),cc in sorted(tab.items()):
        h,v=gs[i];q=v[d];words=[int(x,16)for x in cc]
        physical(h,words,S)
        if words:pairs.add((i,d));profiles.add(tuple(sorted(q)))
        a,b=expand(words,q)
        stats['strict']+=len(a);stats['dominated']+=len(b)
        lengths=Counter(w.bit_count()for w in words)
        for k,count in lengths.items():stats[str(k)]+=count
        subs.append([i,d,len(a),len(b),family_hash(a),family_hash(b)])
    assert pairs=={(i,d)for i,d,_ in read('result.json.gz')['pairs']}
    sigs=sum(tuple(sorted(85-i-j for i,j in t))in profiles for t in domain())
    ck=dict(stats=dict(stats),per_pair=subs,far_signatures=sigs,
            charts=len(pairs),feasible_spectra=len(profiles),terminal=terminals())
    out=D/'final.json'
    if '--record'in sys.argv:out.write_text(json.dumps(dict(checked=ck,cpu_s=cpu()-t),indent=2)+'\n')
    else:assert ck==json.loads(out.read_text())['checked']
    print({k:v for k,v in ck.items()if k!='per_pair'},cpu()-t)
if __name__=='__main__':run()
