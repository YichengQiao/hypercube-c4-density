"""Exact physical-star checker, without the discovery LP or orbit averaging."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
import json,sys,time
import signed
from cover import flow

D=Path(__file__).resolve().parent
roots={0,15,240}
targets=(88,85,85,85,85,85,85,85)
def verify(c,mask_rows):
    mask_rows={tuple(z) for z in mask_rows}
    assert mask_rows=={tuple(z) for z in c['loss']}
    seen=set()
    rhs=0
    physical={v:[] for v in range(256) if not v.bit_count()%2}
    for tag,axes,base,w in c['prices']:
        assert (tag,axes,base) not in seen and type(w) is int
        seen.add((tag,axes,base))
        n=axes.bit_count()
        if tag in ('axis','omit'):
            assert n==1 and not base&~axes
            i=axes.bit_length()-1; bit=int(bool(base))
            if tag=='axis':assert base==0
            bound=targets[i] if tag=='axis' else c['demands'][2*i+bit]
            included=lambda v:tag=='axis' or v&axes==base
        else:
            assert axes<256 and not base&axes
            included=lambda v: v&~axes==base
            if tag=='clique':
                assert n in (2,3) and w<=0
                bound=1
            elif tag=='edges':
                assert n in (4,5,6) and w<=0
                bound={4:24,5:56,6:132}[n]
            else:
                assert n==6 and tag in ('stars','full')
                i,j=[i for i in range(8) if not axes>>i&1]
                k=sum(included(x) for x in roots)
                r=int((i,j,base>>i&1,base>>j&1) in mask_rows)
                if tag=='stars':bound=158-3*r-3*((k+1)//2)
                else:
                    assert w<=0
                    bound=k+k%2+2*r
        rhs+=bound*w
        for v,terms in physical.items():
            if included(v):terms.append((tag,axes,w))

    best=0
    states=0
    # For each physical site sum each input multiplier onto that site's
    # complete 256-entry star table; no stabilizer orbit sums are used.
    local={}
    def entry(tag,axes):
        if (tag,axes) in local:return local[tag,axes]
        values=[]
        for s in range(256):
            d=(s&axes).bit_count()
            if tag=='axis':z=d
            elif tag=='omit':z=(not d and s.bit_count()==6)
            elif tag=='edges':z=d
            elif tag=='stars':z=comb(d,3)-int(d==6)
            else:z=int((s&axes)==axes)
            values.append(z)
        local[tag,axes]=values
        return values
    for v,terms in physical.items():
        domain=([255] if v in roots else [s for s in range(256) if s.bit_count() in (5,6)
            and all((v^x).bit_count()!=2 or (s&(v^x))!=v^x for x in roots)])
        values=[0]*len(domain)
        for tag,axes,w in terms:
            table=entry(tag,axes)
            values=[a+w*table[s] for s,a in zip(domain,values)]
        best+=max(values)
        states+=len(domain)
    assert rhs-best==c['gap'] and rhs>best
    return dict(rhs=rhs,physical_max=best,integer_gap=rhs-best,
                physical_vertex_stars=states,price_terms=len(seen),
                price_kinds=sorted({r[0] for r in c['prices']}))

def main(record):
    before=time.process_time()
    tested=Counter();cut_pass=[];orbits=Counter();classes={}
    cards={};full_summary=Counter()
    for e in (0,1,4):
        mult=Counter(tuple(sum(i<4 for i in p) for p in L if 0 not in p) for L in signed.normal(e))
        cards[e]=mult
    for e,L,r,terms,m in signed.configurations(False,True):
        typ=tuple(sum(i<4 for i in p) for p in L if 0 not in p)
        mult=cards[e][typ]
        val,S,T=flow(terms,m)
        tested[e]+=1
        full_summary[e,val==68]+=mult
        if val==68:
            assert e==4 and all(m[2*i+1]==(6 if i<4 else 1) for i in (1,2,3,5,6,7))
            loss=tuple((i,j,int(h in r[i][0]),int(h in r[j][0])) for h,(i,j) in enumerate(L))
            sb={j if i==4 else i for i,j,s,t in loss if (s if i==4 else t)}
            key=(len(sb&{1,2,3}),len(sb&{5,6,7}))
            orbits[key]+=1
            cut_pass.append(dict(loss=loss,demands=m,group=key))
            classes.setdefault(key,[]).append((loss,m))
    assert len(cut_pass)==21 and set(classes)=={(0,1),(1,0),(1,3),(2,2),(3,1)}
    checks={}
    for key,group in sorted(classes.items()):
        name=''.join(map(str,key));p=D/f'price-{name}.json';c=json.loads(p.read_bytes())
        L,m=next((L,m) for L,m in group if c['loss']==[list(row) for row in L])
        assert c['demands']==m
        # Permuting coordinates {1,2,3} and {5,6,7} preserves the normalized
        # roots, all axis quotas, and fixes 0,4; check a concrete transporter per row.
        from itertools import permutations,product
        for other,om in group:
            hit=False
            for a,b in product(permutations((1,2,3)),permutations((5,6,7))):
                perm=(0,*a,4,*b)
                images=set()
                for i,j,s,t in L:
                    x,y=perm[i],perm[j]
                    images.add((x,y,s,t) if x<y else (y,x,t,s))
                if images==set(other) and all(m[2*i+s]==om[2*perm[i]+s] for i in range(8) for s in range(2)):
                    hit=True;break
            assert hit
        checks[name]={'sha256':sha256(p.read_bytes()).hexdigest(),**verify(c,L),'rows':len(group)}
    result=json.loads(json.dumps(dict(full_count=[[e,b,n] for (e,b),n in sorted(full_summary.items())],
                reduced_inputs=tested,curve=cut_pass,tariffs=checks)))
    cpu=round(time.process_time()-before,3)
    file=D/'proof.json'
    if record:file.write_text(json.dumps(dict(checked=result,cpu_seconds=cpu),separators=(',',':'))+'\n')
    else:assert result==json.loads(file.read_bytes())['checked']
    print(result['full_count'],{k:v['integer_gap'] for k,v in checks.items()},cpu,flush=True)

if __name__=='__main__':main('--record' in sys.argv)

