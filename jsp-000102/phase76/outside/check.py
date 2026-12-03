"""Integer-only certificate verifier and Lean data generator."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json,gzip,sys,hashlib,time
D=Path(__file__).resolve().parent
def key(x,y):return 8*x+(x^y).bit_length()-1
def read(p):
    es=set()
    for l in p.read_text().splitlines():
        x,y=map(int,l.split());e=key(x,y)
        assert 0<=x<y<256 and (x^y).bit_count()==1 and e not in es
        es.add(e)
    return es
def run():
    t=time.process_time()
    u=read(D.parents[1]/'phase75/plus/audit/outside.edges')
    full={key(x,y)for x in range(256)for y in range(x+1,256)if (x^y).bit_count()==1}
    addresses=sorted((x,a,b)for a,b in combinations(range(8),2)for x in range(256)if not x&(1<<a|1<<b))
    sq=[{key(x,x+2**a),key(x,x+2**b),key(x+2**a,x+2**a+2**b),key(x+2**b,x+2**b+2**a)}for x,a,b in addresses]
    assert len(u)==679 and len(full)==1024 and len(sq)==1792
    obj=json.loads(gzip.decompress((D/'proof.json.gz').read_bytes()))
    scale=obj['scale'];assert scale==100000
    chart={};hi=0;counts=Counter()
    for fix,price,up,ed in obj['checked']+[[list(range(8)),{},679,[]]]:
        j=sum(1<<d for d in fix)
        assert j not in chart and len(fix)==j.bit_count()
        mut={e for e in full if e%8 not in fix};possible=u|mut
        l=Counter();cost=0;words=[]
        for i,w in price.items():
            row=sq[int(i)]
            assert row<=possible and isinstance(w,int) and w>0
            cost+=w
            for e in row&mut:l[e]+=w
            x,a,b=addresses[int(i)]
            words.append((w<<14)+(b<<11)+(a<<8)+x)
        net=cost-sum(max(0,v-scale)for v in l.values())
        assert scale*len(possible) < (up+1)*scale+net
        assert set(ed)<=mut
        g=u^set(ed)
        assert len(g)==up and all(not f<=g for f in sq)
        chart[j]=[up,sum(1<<e for e in g),*words]
        counts[8-len(fix),up]+=1
        if up>hi:
            hi=up;best=g;edits=ed
    assert set(chart)=={m for m in range(256)if m.bit_count()>=2}
    assert hi==682 and read(D/'best.edges')==best
    rows=[[sum(1<<e for e in u)]]+[chart.get(k,[0])for k in range(256)]
    raw=('\n'.join(' '.join(map(str,r))for r in rows)+'\n').encode()
    f=D/'prices.txt'
    if '--record'in sys.argv:f.write_bytes(raw)
    assert f.read_bytes().replace(b'\r\n',b'\n')==raw
    cols=[sum(e%8==j for e in best)for j in range(8)]
    neg=min(full-best);bad=sum(row<=best|{neg}for row in sq);assert bad
    sig={i:sum(len(row&best)==i for row in sq)for i in range(5)}
    ck=dict(rows=[[k,h,c]for(k,h),c in sorted(counts.items())],prices=hashlib.sha256(raw).hexdigest(),columns=cols,edits=edits,squares=list(sig.values()),negative=[neg,bad])
    obj=dict(checked=ck,cpu_s=time.process_time()-t)
    f=D/'check.json'
    if '--record'in sys.argv:f.write_text(json.dumps(obj,indent=1)+'\n')
    assert json.loads(f.read_text())['checked']==ck
    print(obj)
if __name__=='__main__':run()
