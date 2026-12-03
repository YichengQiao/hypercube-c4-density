import collections,gzip,itertools,json,sys,time,hashlib
from pathlib import Path
base=Path(__file__).resolve().parent
def run():
    start=time.process_time();hists=[];bad=[];tot=[]
    for n in [132,131]:
        p=base.parents[1]/f'phase64/census/atlas{n}.json.gz'
        T=collections.Counter();H=collections.Counter()
        for r,g in enumerate(json.loads(gzip.decompress(p.read_bytes()))['graphs']):
            for i,w in enumerate(g[:6]):
                t=w.bit_count()
                if t!=23 and not (n==132 and t==22):continue
                strong=set()
                for j,u in enumerate(g[:6]):
                    if j==i:continue
                    bit=2**(i-(j<i))
                    for l in range(32):
                        if l&bit or not ((u>>l)&(u>>(l+bit))&1):continue
                        x=l%(1<<j)+(l>>j)*(2<<j)
                        strong.update([x,x+2**j])
                weak=[x for x in range(64)if not x>>i&1 and x not in strong]
                T[t,len(weak)]+=1
                f=any(all((x^y).bit_count()>=3 for x,y in itertools.combinations(s,2))for s in itertools.combinations(weak,3))
                if f:bad.append([n,r,i,t,len(weak)])
                H[t,f]+=1
        hists.append(dict(n=n,weak=sorted([*k,v]for k,v in T.items()),triples=sorted([*k,v]for k,v in H.items())))
    assert not bad
    assert max(j for i,j,z in hists[0]['weak'] if i==23)==1
    out=base/'weak.json';secs=round(time.process_time()-start,3)
    if '--record' in sys.argv:out.write_text(json.dumps(dict(checked=hists,cpu_s=secs),indent=1)+'\n')
    else:assert hists==json.loads(out.read_bytes())['checked']
    print(hists,len(bad),secs)
if __name__=='__main__':run()
