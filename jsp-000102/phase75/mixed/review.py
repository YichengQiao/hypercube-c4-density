"""Clause-based independent enumeration of full local variant sets."""
from run import *
from itertools import combinations
def load(p):return {tuple(map(int,s.split()))for s in p.read_text().splitlines()}
def remove(x,j):return (x&((1<<j)-1))+((x>>(j+1))<<j)
def facet(E,j,h):
    return {(remove(a,j),remove(b,j))for a,b in E if a>>j&1==h and b>>j&1==h}
def table(es):
    r=[0]*7
    for a,b in es:
        k=(a^b).bit_length()-1
        r[k]|=1<<remove(a,k)
    return tuple(r)
def separate(changes,out=frozenset()):
    if sum((i^j).bit_count()<3 for i,j in combinations(out,2))>=2:return False
    for a,b in changes:
        if not ({a,b}&out):
            return separate(changes,out|{a})or separate(changes,out|{b})
    return True
def info():
    faces=[]
    for q in srcs:
        for j in range(8):
            for h in (0,1):faces.append(facet(load(q),j,h))
    g=load(N/'n5.edges')
    result=[]
    for i,h in [(32,0),(65,1)]:
        e=facet(g,7,h);changes=e^faces[i]
        assert len(changes)==17
        squares=[(x,x+u,x+v,x+u+v)for u,v in combinations([1<<j for j in range(7)],2)
                 for x in range(128) if not x&(u|v)]
        cols=[list(v)for v in squares if all(set(k)&set(v)for k in changes)]
        result.append([len(e),cols,separate(changes)])
    return result,sorted(set(map(table,faces)))
def main(f,cap):
    t=cpu()
    result,inputs=info();print(result,len(inputs),flush=True)
    source=(N/'local.cpp').read_text().split('struct Bank')[0]+(N/'review.cpp').read_text()
    with tempfile.TemporaryDirectory()as td:
       p=Path(td)/'scan'
       subprocess.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',p],input=source.encode(),check=True)
       r=subprocess.check_output([p,str(f)],input=''.join(' '.join(map(str,z))+'\n'for z in inputs).encode(),timeout=cap)
    ck=dict(stats=stats(N/'n5.edges'),origins=result,counts=list(map(int,r.split())))
    obj=dict(checked=ck,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    lock=N/('review.json' if f==1 else 'review-'+str(f)+'.json')
    if '--record'in sys.argv:lock.write_text(json.dumps(obj,indent=1)+'\n')
    if lock.exists():assert json.loads(lock.read_text())['checked']==ck
    print(obj)
if __name__=='__main__':main(int(sys.argv[1]),int(sys.argv[2]))
