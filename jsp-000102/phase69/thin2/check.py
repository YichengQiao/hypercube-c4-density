import collections,hashlib,itertools,json,sys,time
from pathlib import Path
D=Path(__file__).resolve().parent;J=D.parents[1]
E=[(x,x+2**i) for i in range(5) for x in range(32) if not x>>i&1]
star=[sum(1<<k for k,e in enumerate(E) if v in e) for v in range(32)]
def cover(w):
    adj={x:[] for x in range(32) if x.bit_count()%2==0};m={}
    for i,(x,y) in enumerate(E):
        if not w>>i&1:continue
        if x not in adj:y,x=x,y
        adj[x].append(y)
    def dfs(x,z):
        for y in adj[x]:
            if y in z:continue
            z.add(y)
            if y not in m or dfs(m[y],z):m[y]=x;return True
        return False
    for x in adj:dfs(x,set())
    return len(m)
def main():
    t=time.process_time();path=J/'phase63/nextfaces/high-five.json';raw=path.read_bytes()
    data=json.loads(raw);sys.path.insert(0,str(J/'phase68/cuts/isolated'))
    from scan import images
    f=set();odd=[];hist=collections.Counter();roots=[]
    for e,w,n in data:
        s=[((w>>i)&65535).bit_count() for i in range(0,80,16)]
        if e==56:
            assert not any(x%2 for x in s) and min((w&a).bit_count() for a in star)>=3
            labels=images(w);assert len(labels)==n and not labels&f;f|=labels
        if e==55 and all(x%2 for x in s):
            assert min((w&a).bit_count() for a in star)>=2
            points=[i for i,a in enumerate(star) if (w&a).bit_count()<=2];hist[len(points)]+=1
            for x,y in itertools.combinations(points,2):
                if (x^y).bit_count()>=3:roots.append((w,x,y))
    assert len(f)==10160 and len(roots)==4
    rec=[]
    for w,x,y in roots:
        free=[z for z in sorted(f) if not (star[x]|star[y])&w&z]
        matched=[(z,cover(w&z)) for z in free]
        rec.append(dict(word=hex(w),holes=[x,y],candidates=len(free),matching=sorted(collections.Counter(m for z,m in matched).items()),rem=[hex(z) for z,m in matched if m<=12]))
    ck=dict(source_sha256=hashlib.sha256(raw).hexdigest(),degree_two_distribution=sorted(hist.items()),labelled_maxima=len(f),cases=rec)
    ck=json.loads(json.dumps(ck));cost=round(time.process_time()-t,3)
    out=D/'check.json'
    if '--record' in sys.argv:out.write_text(json.dumps(dict(checked=ck,cpu_seconds=cost),indent=1)+'\n')
    else:assert ck==json.loads(out.read_bytes())['checked']
    print([(x['holes'],x['matching'],len(x['rem'])) for x in rec],cost)
if __name__=='__main__':main()

