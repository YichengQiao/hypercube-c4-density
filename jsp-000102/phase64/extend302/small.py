"""Directly enumerate every crossing set on local Q1,Q2,Q3 and challenge the stored rational points."""
from coherent import *

def local(g,k):
    results=[]
    for ax in combinations(range(7),k):
        mask=sum(1<<d for d in ax)
        for loc in range(128):
            if loc&mask:continue
            v=[loc+sum(((x>>i)&1)<<d for i,d in enumerate(ax)) for x in range(1<<k)]
            e=[(v[x],d) for h,d in enumerate(ax) for x in range(1<<k) if not x>>h&1]
            w=sum(1<<i for i,(x,d) in enumerate(e) if (x,x+(1<<d)) in g)
            results.append((w,[index[t] for t in e],[448+x for x in v]))
    return results
def main(record):
    wall=time.monotonic();c=time.process_time();L,_,_=sources();points=json.loads((D/'coherent.json').read_bytes())['roots']
    groups={d:[local(g,d) for g in L] for d in (1,2,3)}
    raw=''
    for d in (1,2,3):
        ks=sorted({w for row in groups[d] for w,e,v in row});raw+=str(len(ks))+'\n'+' '.join(map(str,ks))+'\n'
    with tempfile.TemporaryDirectory() as td:
        t=Path(td)/'small';compile(D/'small.cpp',t);out=subprocess.check_output([t],input=raw.encode())
    prices={(r[0],r[1]):r[2:] for r in (list(map(int,s.split())) for s in out.splitlines())}
    result=[]
    for j,p in enumerate(points):
        v=p['assignment'];bad=0;minimum=10**30;scale=p['scale'];symmetries=1
        if j in (17,19):
            v=[0]*576;symmetries=0
            for a in permutations(range(3)):
                for b in permutations(range(3,6)):
                    perm=a+b+(6,)
                    for tr in range(128):
                        if relocate(L[j],perm,tr)!=L[j]:continue
                        symmetries+=1
                        image=[tr^sum(((x>>i)&1)<<perm[i] for i in range(7)) for x in range(128)]
                        for ix,(x,d) in enumerate(ed):
                            new=index[image[x]&~(1<<perm[d]),perm[d]];v[new]+=p['assignment'][ix]
                        for x in range(128):v[448+image[x]]+=p['assignment'][448+x]
            scale*=symmetries
        for d in (1,2,3):
            for w,e,V in groups[d][j]:
                nh=sum(v[a] for a in e);nc=sum(v[a] for a in V)
                for (a,b),bound in zip(ab,prices[d,w]):
                    gap=scale*bound-a*nh-b*nc;bad+=gap<0;minimum=min(minimum,gap)
        result.append([bad,minimum,scale,symmetries])
    f=D/'small.json';u=resource.getrusage(resource.RUSAGE_CHILDREN)
    if record:f.write_text(json.dumps(dict(checked=result,source_tables=len(prices),cost=dict(cpu_seconds=round(time.process_time()-c+u.ru_utime+u.ru_stime,3),wall_seconds=round(time.monotonic()-wall,3))),indent=1)+'\n')
    else:assert result==json.loads(f.read_bytes())['checked']
    print(result)
if __name__=='__main__':main('--record' in sys.argv)
