"""Independent missing-axis star enumeration and physical-transporter audit."""
import argparse,hashlib,json,math,resource,subprocess,tempfile,time
from collections import Counter
from itertools import combinations,permutations,product
from pathlib import Path
D=Path(__file__).resolve().parent;G=D.parent/'global';roots=(0,15,240)
even=[x for x in range(256) if x.bit_count()%2==0]
def canon(signature):
    losses,m=signature
    def image(p):
        mapped=[]
        for i,j,s,t in losses:
            x,y=p[i],p[j];mapped.append((x,y,s,t) if x<y else (y,x,t,s))
        dem=[-1]*16
        for i in range(8):dem[2*p[i]:2*p[i]+2]=m[2*i:2*i+2]
        return tuple(sorted(mapped)),tuple(dem)
    return min(image((0,*a,*b)) for a,b in product(permutations((1,2,3)),permutations((4,5,6,7))))
def norm(loss,m):return tuple(sorted(tuple(q) for q in loss)),tuple(m)
def parse(text):
    counts={};rows={}
    for line in text.splitlines():
        pref,*fields=line.split();x,*v=map(int,fields)
        if pref=='R':counts[x]=v;continue
        assert pref=='S' and len(v)==22
        loss=[]
        for t in v[:6]:
            i,j=divmod(t//4,8);s,b=divmod(t%4,2);loss.append((i,j,s,b))
        r=norm(loss,v[6:]);assert r not in rows;rows[r]=x
    assoc=Counter(canon(r) for r in rows)
    old=json.loads((G/'proof.json').read_text())['checked']
    assert {norm(k['loss'],k['demands']) for k in old['curve']}=={s for s,v in rows.items() if v==4}
    return counts,rows,assoc
def missing_domains():
    dom={}
    for x in even:
        if x in roots:dom[x]=[0];continue
        pairs=[x^y for y in roots if (x^y).bit_count()==2]
        dom[x]=[sum(1<<i for i in c) for n in (2,3) for c in combinations(range(8),n)
                   if all(any((a>>i)&1 for i in c) for a in pairs)]
    return dom
def terms_physical(z,dom):
    m=z['demands'];S=set(tuple(q) for q in z['loss']);value={v:[0]*len(d) for v,d in dom.items()}
    expected=0;seen=set();kinds=Counter()
    for name,mask,anchor,a in z['prices']:
        key=(name,mask,anchor);assert key not in seen;seen.add(key);kinds[name]+=1
        assert type(a) is int and 0<mask<256
        if name=='axis':
            assert mask.bit_count()==1 and anchor==0
            right=88 if mask==1 else 85;sites=even
        elif name=='omit':
            assert mask.bit_count()==1 and anchor in (0,mask)
            right=m[2*(mask.bit_length()-1)+int(anchor!=0)];sites=[v for v in even if v&mask==anchor]
        else:
            assert not anchor&mask
            sites=[x for x in even if x&(~mask)==anchor]
            if name=='clique':
                assert mask.bit_count() in (2,3) and a<=0;right=1
            else:
                assert name in ('stars','full') and mask.bit_count()==6
                i,j=[d for d in range(8) if not(mask>>d&1)]
                k=sum(x in sites for x in roots)
                r=int((i,j,(anchor>>i)&1,(anchor>>j)&1) in S)
                if name=='full':assert a<=0;right=k+(k%2)+2*r
                else:right=158-3*((k+1)//2+r)
        expected+=a*right
        # The assignment is encoded by coordinates OMITTED from the star.
        for v in sites:
            vals=value[v]
            for n,w in enumerate(dom[v]):
                inside=w&mask
                if name=='axis':f=int(not inside)
                elif name=='omit':f=int(w.bit_count()==2 and bool(inside))
                elif name=='stars':
                    degree=6-inside.bit_count();f=(degree*(degree-1)*(degree-2))//6-int(degree==6)
                else:f=int(not inside)
                vals[n]+=a*f
    ceiling=sum(max(y) for y in value.values())
    assert expected>ceiling and expected-ceiling==z['gap']
    return dict(required=expected,site_max=ceiling,gap=expected-ceiling,price_kinds=dict(sorted(kinds.items())))
def identity():
    root_hist=[]
    for i in range(8):
        pair=[]
        for s in range(2):
            rs=[v for v in roots if v>>i&1==s]
            parity=sum(sum(v>>j&1==b for v in rs)%2 for j in range(8) if j!=i for b in range(2))
            pair.append((len(rs),parity))
        root_hist.append(pair)
    assert root_hist==[[(2,8),(1,7)]]*8
    # For all allowed physical per-vertex degrees, check the local term used
    # when summing the fourteen six-face losses of a signed seven-face.
    from math import comb
    for d in (5,6,8):
        for missed in (0,1):
            if d==8 and missed:continue
            d7=d-1+missed
            weight=2*comb(d7,6)-8*comb(d7,3)
            assert weight==(-32-48*(d==6)-234*(d==8)-48*(d==5 and missed)-78*(d==6 and missed))
    return root_hist
def cpu():return sum(sum(resource.getrusage(r)[:2]) for r in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN))
def main(record):
    tic=cpu();clock=time.monotonic();identity()
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'audit'
        subprocess.run(['g++','-std=c++17','-O3',D/'enumerate.cpp','-o',exe],check=True)
        table=subprocess.check_output([exe],text=True)
    counts,rows,assoc=parse(table)
    assert sum(c[0] for c in counts.values())==168448 and len(rows)==84 and len(assoc)==5
    assert sum(counts[e][0] for e in (0,1,4))==147968
    dom=missing_domains();assert sum(map(len,dom.values()))==7683
    prices={}
    for p in sorted(G.glob('price-*.json')):
        z=json.loads(p.read_text());key=canon(norm(z['loss'],z['demands']))
        assert key in assoc
        label=p.stem.split('-')[1]
        prices[label]=dict(raw_orbit_size=assoc.pop(key),**terms_physical(z,dom))
    assert not assoc
    out=dict(raw_axes=counts,raw_signed_rows=168448,normal_axes_014=147968,raw_pass=84,normalized_pass=21,
             physical_site_domain=7683,tariffs=prices,raw_table_sha256=hashlib.sha256(table.encode()).hexdigest())
    out=json.loads(json.dumps(out));dest=D/'audit.json';cost=dict(cpu=round(cpu()-tic,3),wall=round(time.monotonic()-clock,3),peak_kib=max(resource.getrusage(r).ru_maxrss for r in (resource.RUSAGE_CHILDREN,resource.RUSAGE_SELF)))
    if record:dest.write_text(json.dumps(dict(checked=out,cost=cost),indent=2)+'\n')
    else:assert out==json.loads(dest.read_text())['checked']
    print('all labelled:',out['raw_signed_rows'],out['raw_pass'],'five gaps:',[v['gap'] for v in prices.values()],cost)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');main(ap.parse_args().record)
