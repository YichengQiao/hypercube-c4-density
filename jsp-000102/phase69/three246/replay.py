"""Two independent checks of the oriented five-cube overlap."""
from far import build,decode,halves,possible
from scan import D,bank,rows,load
from collections import Counter
from itertools import permutations
import sys,json,time,hashlib

SIG=[(20,22,11,441),(20,22,12,463)]
def pull(row):
    _,k,e,p=row
    join={}
    for i,values in enumerate(p):
        for x,n in zip((x for x in range(8) if x>>i&1==0),values,strict=True):
            join[x,x+2**i]=n
    return k,e,join
def boards():
    base=load(rows)
    group=json.loads((rows.parent/'geometry247.json').read_bytes())['checked']['parity_and_physical']
    assert len(group)==109
    pure=[]
    for n in group:
        k,e,j=pull(base[n])
        sizes=[sum(e[x]for x in range(8) if x>>d&1)+
                sum(z for (x,y),z in j.items() if (x&y)>>d&1)for d in range(3)]
        if sizes!=[246]*3:continue
        assert k[2:4]==[5,2] and e[2:4]==[44,40] and j[2,3]==j[1,3]==23
        assert sum(e[:4])+sum(z for (x,y),z in j.items() if y<4)==264
        pure.append(n)
    assert sorted(pure)==[114,256,384]
    return pure

def direct():
    rows=[g[:6]for g in load(bank)['graphs']]
    words=''.join(' '.join(map(str,g))+'\n'for g in rows).encode()
    assert words==(D/'marked.txt').read_bytes() and len(rows)==122
    completions=[Counter(),Counter()]
    anchors=[]
    for idx,g in enumerate(rows):
        E=set()
        for i,q in enumerate(g):
            X=[v for v in range(64)if not v>>i&1]
            E.update((v,v+2**i)for k,v in enumerate(X)if q>>k&1)
        assert len(E)==132
        for h in range(6):
            inside=[[e for e in E if all(v>>h&1==b for v in e)]for b in (0,1)]
            deg=[Counter(v for e in I for v in e)for I in inside]
            for j in range(6):
                if h==j:continue
                for s in (0,1):
                    N=sum(y-x==2**h and x>>j&1==s for x,y in E)
                    F=g[h].bit_count()-N
                    views=[]
                    for b,I in enumerate(inside):
                        edges=[(x,y) if s==0 else (y,x) for x,y in I if y-x==2**j]
                        moment=sum(deg[b][x]**2*deg[b][y] for x,y in edges)
                        a=sum(x>>j&1==y>>j&1==s for x,y in I)
                        signature=(a,len(I)-a-len(edges),len(edges),moment)
                        views.append(signature)
                        if signature in SIG:completions[SIG.index(signature)][N]+=1
                    if (N,F)==(14,11) and [sum(x[k] for x in views)for k in (0,1)]==[40,44]:
                        assert sorted(views)==SIG
                        anchors.append((idx,h,j,1-s))
    assert [min(i)for i in completions]==[13,12]
    assert anchors==[(73,5,4,1),(91,5,4,1)]
    return anchors,completions

def positive():
    lines=(D/'near.edges').read_text().splitlines()
    E={tuple(map(int,line.split()))for line in lines}
    assert len(E)==len(lines)==298
    assert all(0<=x<y<128 and (x^y).bit_count()==1 for x,y in E)
    stats=Counter()
    for x in range(128):
        for y in range(x+1,128):
            if x&y!=x or (x^y).bit_count()!=2:continue
            r=(x^y)&-(x^y)
            stats[sum(pair in E for pair in ((x,x+r),(x,y-r),(x+r,y),(y-r,y)))]+=1
    near=Counter((x//32,y//32) for x,y in E)
    k,e,j=pull(load(rows)[384])
    for a in range(4):
        room=1+2*a
        h=sum(x//32==a and y-x==16 for x,y in E)
        assert h==16-k[room] and near[a,a]==e[room]+h
        for b in range(a+1,4):
            assert near[a,b]==j.get((room,1+2*b),0)
    assert stats=={1:114,3:558}
    return dict(axes=[sum(y-x==2**i for x,y in E)for i in range(7)],squares=stats)

def verify():
    group=boards()
    anchors,evidence=direct()
    assert build()[5,2,44,40,23]==anchors
    physical=[]
    for a in anchors:
        hist=[]
        for r in halves(decode(*a)):
            hist.append(Counter(k[-1]for k,G,U in possible(r)))
        assert [sum(h.values()) for h in hist]==[2,14]
        assert [min(h)for h in hist]==[13,12]
        physical.append(hist)
    paths=[bank,rows,rows.parent/'geometry247.json'] + [D/n for n in ('Moment69.lean','marked.txt','far.py','align.py','scan.py','near.edges','replay.py')]
    return dict(positive=positive(),pure=group,anchors=anchors,signatures=SIG,cubic_counts=evidence,
                physical=physical,sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest()for p in paths})

if __name__=='__main__':
    start=time.process_time()
    checked=json.loads(json.dumps(verify(),sort_keys=True))
    dest=D/'receipt.json';result=dict(checked=checked,cpu_s=round(time.process_time()-start,3))
    if '--record' in sys.argv:dest.write_text(json.dumps(result,indent=2)+'\n')
    else:assert checked==json.loads(dest.read_bytes())['checked']
    print(result)
