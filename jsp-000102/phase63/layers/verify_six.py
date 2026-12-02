"""Independent six-axis proof replay using 65,536-bit truth tables for every local four-cube."""
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path
import gzip,json,sys,time
P=Path(__file__).resolve().parent
E=sorted((x,y) for x,y in combinations(range(256),2) if (x^y).bit_count()==1)
eid={e:i for i,e in enumerate(E)}
directions=[(x^y).bit_length()-1 for x,y in E]
L=1<<22
facecap=(0,0,3,9,24,56,132,304)
allbits=(1<<65536)-1
local_edge={(x,x+(1<<i)):8*i+k for i in range(4)
            for k,x in enumerate([v for v in range(16) if not (v>>i)&1])}
bits=[]
for k in range(16):
    half=1<<k
    bits.append(allbits//((1<<(2*half))-1)*(((1<<half)-1)<<half))
clauses=[]
for i,j in combinations(range(4),2):
    a,b=1<<i,1<<j
    for x in range(16):
        if x&(a|b):continue
        used=[local_edge[e] for e in ((x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b))]
        fixed=sum(1<<k for k in used if k<16);bad=allbits
        for k in used:
            if k>=16:bad&=bits[k-16]
        clauses.append((fixed,allbits^bad))
groups=[sum(1<<u for u in range(256) if u.bit_count()==r) for r in range(9)]
sizes=[[sum(groups[r]<<(256*v) for v in range(256) if v.bit_count()==s) for s in range(9)] for r in range(9)]
@lru_cache(None)
def evaluate(word):
    ok=allbits
    for given,available in clauses:
        if (word&given)==given:ok&=available
    if not ok:return None
    return [next((s for s in range(8,-1,-1) if ok&sizes[r][s]),-999) for r in range(9)]

def partitions(G,a,b,i,j):
    ds=(a,b,i,j);ms=sum(1<<k for k in ds)
    lifted=[sum(((x>>k)&1)<<d for k,d in enumerate(ds)) for x in range(16)]
    out=[]
    for v in range(256):
        if v&ms:continue
        mask=0;U=[];V=[]
        for (s,t),local in local_edge.items():
            edge=(v+lifted[s],v+lifted[t]);which=local//8
            if which<2:
                if edge in G:mask|=1<<local
            else:(U if which==2 else V).append(eid[edge])
        out.append((evaluate(mask),U,V))
    return out
def max_second(sections,n):
    poss={0:0}
    for arr,U,V in sections:
        if arr is None:return -1
        enlarged={}
        for a,b in poss.items():
            for j,r in enumerate(arr):
                if r>=0 and a+j<=n:enlarged[a+j]=max(enlarged.get(a+j,-1),b+r)
        poss=enlarged
    return poss.get(n,-1)
def base_rows():
    out=[]
    for d in range(2,8):
        for T in combinations(range(8),8-d):
            m=sum(1<<i for i in T);part={}
            for e,(x,y) in enumerate(E):
                if ((x^y)&m)==0:part.setdefault(x&m,[]).append(e)
            out.extend(([(v,1) for v in part[k]],facecap[d]) for k in sorted(part))
    return out
def main(record):
    tic=time.process_time()
    archive=json.loads(gzip.decompress((P/'prices-six.json.gz').read_bytes()))
    swapped=json.loads(gzip.decompress((P/'movable.json.gz').read_bytes()))
    assert archive['den']==swapped['den']==L;fixed=base_rows();out={}
    for name,table in archive['proofs'].items():
        G={tuple(map(int,line.split())) for line in (P/(name+'.edges')).read_bytes().splitlines()}
        assert G<=set(E) and len(G)==683
        shape=[sum(x^y==1<<d for x,y in G) for d in range(8)];assert sorted(shape)==[85]*7+[88]
        heavy=shape.index(88);prices={(a,b):[(heavy,c,u)] for a,b,c,relax,u in table};outrows=[]
        for a,b,newh,c,val,u in swapped['rows']:
            assert name=='cap18' and u
            prices.setdefault((a,b),[]).append((newh,c,u))
        for a,b in combinations(range(8),2):
            free=[d for d in range(8) if d not in (a,b)]
            compatible=[heavy] if heavy not in free else free
            surviving=set(compatible);flags={k:[] for k in compatible};rows=[]
            for i,j in combinations(free,2):
                ss=partitions(G,a,b,i,j)
                for h in sorted(surviving):
                    p=max_second(ss,85+3*(i==h))
                    if p<85+3*(j==h):
                        surviving.remove(h);flags[h]=['Q4',i,j,p]
                if (a,b) not in prices:continue
                for arr,U,V in ss:
                    assert arr is not None
                    for ax in range(4):
                        for by in range(4):
                            if gcd(ax,by)!=1:continue
                            val=max(ax*r+by*s for r,s in enumerate(arr) if s>=0)
                            if val!=8*(ax+by):rows.append(([(e,ax) for e in U if ax]+[(e,by) for e in V if by],val))
            for chart_heavy,reported,terms in prices.get((a,b),[]):
                score=[L]*1024;c0=0;coeff=[0]*8
                facets=fixed+rows
                assert all(isinstance(w,int) and w>0 and 0<=k<len(facets)+8 for k,w in terms)
                assert len({k for k,w in terms})==len(terms)
                for k,w in terms:
                    if k<len(facets):tpl,rhs=facets[k];c0+=w*rhs
                    else:
                        d=k-len(facets);coeff[d]=w;tpl=[(v,1) for v in range(1024) if directions[v]==d]
                    for e,m in tpl:score[e]-=w*m
                c0+=sum(v*int(E[e] in G) if directions[e] in (a,b) else max(0,v) for e,v in enumerate(score))
                assert c0+85*sum(coeff)+3*coeff[chart_heavy]==reported<683*L
                for h in sorted(surviving):
                    bound=c0+85*sum(coeff)+3*coeff[h]
                    if bound<683*L:flags[h]=['price',bound];surviving.remove(h)
            assert not surviving
            outrows.append([a,b,flags,sorted(surviving)])
        out[name]=dict(same_heavy=28,any_heavy=sum(not r[-1] for r in outrows),rows=outrows)
    result=json.loads(json.dumps(out));p=P/'six-audit.json'
    if record:p.write_text(json.dumps(dict(checked=result,cpu=round(time.process_time()-tic,3)),indent=1)+'\n')
    else:assert result==json.loads(p.read_bytes())['checked']
    print([(k,v['same_heavy'],v['any_heavy']) for k,v in result.items()],round(time.process_time()-tic,3))
if __name__=='__main__':main('--record' in sys.argv)
