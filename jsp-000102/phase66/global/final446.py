"""Recheck every retained physical-tariff separation on all its marked 446 arrays."""
from collections import Counter
from functools import cache
from itertools import product
from math import comb
from hashlib import sha256
from pathlib import Path
import json,sys,time
import boards446
D=Path(__file__).resolve().parent

@cache
def row_value(tag,a,v):
    n=(a&v).bit_count()
    if tag=='edges' or tag=='axis':return n
    if tag=='omit':return int(v.bit_count()==6 and n==0)
    if tag=='stars':return comb(n,3)-int(n==6)
    return int((a&v)==a)

def verify(group,c):
    l,m,boards=group
    assert tuple(c['demands'])==m and tuple(c['incidences'])==l
    rhs0=0;pay=Counter();terms={x:[] for x in range(256) if x.bit_count()%2==0}
    roots=boards446.ROOT
    seen=set()
    for tag,active,base,w in c['prices']:
        assert isinstance(w,int) and (tag,active,base) not in seen
        seen.add((tag,active,base))
        size=active.bit_count()
        if tag in ('axis','omit'):
            i=active.bit_length()-1;assert size==1 and not base&~active
            if tag=='axis':assert not base
            v=(88 if i==0 else 85) if tag=='axis' else m[2*i+int(bool(base))]
            vertices=terms if tag=='axis' else [x for x in terms if x&active==base]
        else:
            assert 0<=active<256 and 0<=base<256 and not active&base
            vertices=[x for x in terms if x&~active==base]
            if tag=='clique':assert size in (2,3) and w<=0;v=1
            elif tag=='edges':assert size in (4,5,6) and w<=0;v={4:24,5:56,6:132}[size]
            else:
                assert size==6 and tag in ('stars','full')
                i,j=[i for i in range(8) if not active>>i&1]
                code=16*(2*i+(base>>i&1))+2*j+(base>>j&1)
                k=sum(x in vertices for x in roots)
                if tag=='stars':
                    v=158-3*((k+1)//2);pay[code]-=3*w
                else:
                    assert w<=0;v=k+k%2;pay[code]+=2*w
        for x in vertices:terms[x].append((tag,active,w))
        rhs0+=w*v
    required=min(rhs0+sum(pay[z] for z in board) for board in boards)
    upper=0;physical=0
    for x,tt in terms.items():
        allowed=[255] if x in roots else [s for s in range(256) if s.bit_count() in (5,6) and
                    all((r^x).bit_count()!=2 or (s&(r^x))!=(r^x) for r in roots)]
        scores=[0]*len(allowed)
        for tag,a,w in tt:scores=[v+w*row_value(tag,a,s) for v,s in zip(scores,allowed)]
        upper+=max(scores);physical+=len(allowed)
    assert required-upper==c['gap']>0
    return dict(required=required,site_upper=upper,gap=required-upper,physical_stars=physical,
                rows=len(boards),tariff_rows=len(seen),tariff_kinds=sorted({r[0] for r in seen}))

def main(rec):
    start=time.process_time();out=[]
    classes=boards446.group()
    key={ (l,m):i for i,(l,m,_) in enumerate(classes)}
    inputs={i:(tuple(l),tuple(m)) for i,h,z,l,m in json.loads((D/'pool.json').read_bytes())['remaining']}
    baseline=json.loads((D/'residual.json').read_bytes())
    groups={};labels=Counter();orbits=Counter()
    for i,n,boards in baseline['report']:
        if not boards:continue
        l,m=inputs[i]
        canon=min((boards446.transform(l,p),boards446.transform(m,p)) for p in boards446.maps())
        groups[i]=key[canon];labels[groups[i]]+=len(boards)
    for i,_ in baseline['representatives']:orbits[groups[i]]+=1
    assert sum(orbits.values())==315 and sum(labels.values())==10794
    for i,g in enumerate(classes):
        path=D/f'group446-{i:02}.json'
        if path.exists():
            raw=path.read_bytes();c=json.loads(raw);assert c['index']==i
            out.append(dict(index=i,sha256=sha256(raw).hexdigest(),**verify(g,c)))
        else:out.append({'index':i,'rows':len(g[-1]),'status':'unresolved by physical tariff'})
        out[-1].update(labelled_arrays=labels[i],complete_array_orbits=orbits[i])
    f=D/'final446.json'
    if rec:f.write_text(json.dumps(dict(checked=out,cpu=round(time.process_time()-start,3)),indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==out
    print([(r['index'],r.get('gap')) for r in out],round(time.process_time()-start,3))
if __name__=='__main__':main('--record' in sys.argv)

