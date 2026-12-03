"""Count parent placements after promoting one locally addable edge, where possible."""
from domain import *
def banks():
    lo,hi,q=inputs()
    a,b=read(D/'candidates.json.gz')['rows']
    p=[r for r,s in zip(lo,a)if not s[0]]
    r=[t for t,s in zip(hi,b)if not s[0]]
    up=[j+[v]for j,v in zip(read(J/'phase73/min37/prisms.json.gz')['low'],read(D.parent/'equality/volume.json.gz'))]
    high=[w[:7]for w in read(J/'phase64/census/atlas132.json.gz')['graphs']if 25 in [u.bit_count()for u in w[:6]]]
    return [[p,up],[r,high]],{tuple(x)for x in q}
def table(rows):
    types=collections.Counter();mass=collections.Counter()
    for g in rows:
        v=sig(g);types[v]+=1;mass[v]+=g[6]//6
    return types,mass
def calc(rec):
    t=time.process_time()
    ds,good=banks();out=[]
    for i in range(2):
        for j in range(2):
            a,va=table(ds[0][i]);b,vb=table(ds[1][j])
            first=second=0
            for x in a:
                for y in b:
                    n=0
                    for p in itertools.permutations(y):
                        n+=any(tuple(sorted(x[k]+p[k]-(k==u)-(k==v)for k in range(5))) in good
                               for u in (range(5)if i else [-1]) for v in (range(5)if j else [-1]))
                    first+=a[x]*vb[y]*n//120;second+=va[x]*b[y]*n//120
            out.append([i,j,first,second,27+i+j])
    info=dict(checked=out,cpu_s=time.process_time()-t)
    lock=D/'lift.json'
    if rec:lock.write_text(json.dumps(info,indent=1)+'\n')
    assert read(lock)['checked']==out
    print(out)
if __name__=='__main__':calc('--record'in sys.argv)
