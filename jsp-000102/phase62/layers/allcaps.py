"""Preserve the exact A counts, D>=53 and Z>=9 while optimizing Q3--Q7 excess."""
import json,random,sys,time
from itertools import combinations
from nearby import P,E,D
ids={e:k for k,e in enumerate(E)}
layers=[];caps=[];incident=[0]*1024
for fixed in range(1,6):
    n=8-fixed;bound={7:304,6:132,5:56,4:24,3:9}[n]
    for ks in combinations(range(8),fixed):
        m=sum(1<<k for k in ks); bins={}
        for e,(x,y) in enumerate(E):
            if not (x^y)&m:bins[x&m]=bins.get(x&m,0)|(1<<e)
        for F in bins.values():
            idx=len(caps);u=F
            while u:
                b=u&-u;incident[b.bit_length()-1]|=1<<idx;u^=b
            layers.append(F);caps.append(bound)
square=[];sqbits=[0]*1024
for x in range(256):
    for i,j in combinations([k for k in range(8) if not x>>k&1],2):
        a,b=1<<i,1<<j
        S=[ids[e] for e in [(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)]]
        for e in S:sqbits[e]|=1<<len(square)
        square.append(sum(1<<e for e in S))
cols=[[e for e,d in enumerate(D) if d==i] for i in range(8)]
def get(name):return sum(1<<ids[tuple(map(int,l.split()))] for l in (P/name).read_bytes().splitlines())
def state(g):
    cnt=[(g&face).bit_count() for face in layers];ex=sum(max(0,v-c) for v,c in zip(cnt,caps))
    over=sum(1<<j for j,(v,c) in enumerate(zip(cnt,caps)) if v>c)
    tight=over|sum(1<<j for j,(v,c) in enumerate(zip(cnt,caps)) if v==c)
    so=[0]*5
    for j,q in enumerate(square):so[(q&g).bit_count()]|=1<<j
    return ex,over,tight,so
def main(record):
    rng=random.Random(620011);g=get('capped-A.edges');seen={g};winner=None;log=[];tic=time.process_time()
    for step in range(86):
        if step==36:
            # This start satisfies every higher-dimensional ceiling before modifying any edge.
            g=get('source-one.edges')
        ex,over,tight,oc=state(g);z=oc[0].bit_count();d=sum(v.bit_count() for v in oc[::2]);f=oc[4].bit_count()
        log.append([z,d,f,ex])
        if (z>=9 and d>=53) and (winner is None or (ex,f)<winner[:2]):winner=(ex,f,g)
        if f==0:break
        only1=oc[1]|oc[3];atleast=[a&tight for a in incident];excess=[a&over for a in incident]
        result=None;ties=[]
        for col in cols:
            add=[e for e in col if not g>>e&1]
            for e in col:
                if not g>>e&1:continue
                se=sqbits[e]
                for b in add:
                    sb=sqbits[b];sm=se&~sb;sp=sb&~se
                    zz=z+(sm&oc[1]).bit_count()-(sp&oc[0]).bit_count()
                    change=sm|sp;dd=d+2*(only1&change).bit_count()-change.bit_count()
                    ff=f-(oc[4]&sm).bit_count()+(oc[3]&sp).bit_count()
                    xx=ex+(atleast[b]&~atleast[e]).bit_count()-(excess[e]&~excess[b]).bit_count()
                    score=ff+15*xx+8*max(0,9-zz)+2*max(0,53-dd)
                    if result is not None and score>result:continue
                    h=g^(1<<e)^(1<<b)
                    if h in seen:continue
                    if score!=result:result=score;ties=[]
                    ties.append(h)
        if not ties:break
        g=rng.choice(ties);seen.add(g)
    ex,f,g=winner
    path=P/'allcaps-A.edges';ss=''.join(f'{x} {y}\n' for e,(x,y) in enumerate(E) if g>>e&1)
    if record:path.write_text(ss)
    else:assert get(path.name)==g
    out=dict(best_full=f,over=ex,steps=log)
    path=P/'allcaps.json';cost=round(time.process_time()-tic,3)
    if record:path.write_text(json.dumps(dict(checked=out,cpu=cost),indent=1)+'\n')
    else:assert json.loads(path.read_bytes())['checked']==out
    print(ex,f,[w for w in log if w[2]==f and w[3]==ex][:2],cost)
if __name__=='__main__':main('--record' in sys.argv)
