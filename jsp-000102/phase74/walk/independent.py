"""Build every edited facet physically and scan directly, skipping base pruning."""
from run import *
def physical():
    sites=range(128)
    pairs=[(x,x+(1<<i))for x in sites for i in range(7)if not (x>>i&1)]
    bits={k:1<<j for j,k in enumerate(pairs)}
    faces=[]
    for x in sites:
        for i,j in itertools.combinations([1<<k for k in range(7) if not (x>>k&1)],2):
            faces.append(bits[x,x+i]+bits[x,x+j]+bits[x+i,x+i+j]+bits[x+j,x+i+j])
    assert len(faces)==672
    tables=[]
    for x in sites:
        E=[bits[p]for p in pairs if x in p]
        M=sum(E);assert len(E)==7
        F=[q for q in faces if q&M];assert len(F)==21
        sub=[sum(s)for j in range(7,-1,-1)for s in itertools.combinations(E,j)]
        tables.append((M,F,sub))
    def modified(word):
        variants=[(word,[])]
        for x,(mask,F,sub)in enumerate(tables):
            mx=-1;good=[]
            for s in sub:
                if s.bit_count()<mx:break
                v=word&~mask|s
                if any(q&v==q for q in F):continue
                mx=s.bit_count()
                if v!=word:good.append(s)
            extra=[]
            for v,used in variants:
                if any((x^y).bit_count()<3 for y in used):continue
                for s in good:extra.append((v&~mask|s,used+[x]))
            variants+=extra
        return [v for v,_ in variants]
    seeds=[J/'phase56/layers-a/pool-299-0.edges',J/'phase62/layers/source-legal.edges',D/'nonodd.edges']
    gs=[[tuple(map(int,l.split()))for l in f.read_text().splitlines()]for f in seeds]
    out=[];size=[]
    for c in range(8):
        strip=lambda x:sum(((x>>j)&1)<<(j-(j>c))for j in range(8)if j!=c)
        for g in gs:
            for side in [0,1]:
                word=sum(bits[strip(x),strip(y)]for x,y in g if (x>>c&1)==(y>>c&1)==side)
                rows=modified(word);size.append(len(rows))
                for w in rows:
                    assert not any(w&q==q for q in faces)
                    out.append(w)
    words=[]
    for w in sorted(set(out)):
        v=[0]*7
        for i,(x,y)in enumerate(pairs):
            if w>>i&1:
                z=y if x.bit_count()%2 else x
                v[(x^y).bit_length()-1]|=1<<(z//2)
        assert sum(k.bit_count()for k in v)==w.bit_count()
        words.append(v)
    return size,words
def main(rec):
    t=cpu()
    sizes,words=physical()
    assert sizes==[n for _,i,j,n,*_ in json.loads((D/'separate.json').read_bytes())['checked']['rows']if i==j]
    data=(str(len(words))+'\n'+'\n'.join(' '.join(map(str,r))for r in words)+'\n').encode()
    with tempfile.TemporaryDirectory()as td:
        p=Path(td)/'ind'
        subprocess.run(['g++','-std=c++20','-O3','-march=native',D/'independent.cpp','-o',p],check=True)
        trials,slow=map(int,subprocess.check_output([p],input=data,timeout=90).split())
        assert trials==len(words)*(len(words)+1)//2*645120
    ck=dict(sizes=sizes,length=sum(sizes),unique=len(words),atlas=hashlib.sha256(data).hexdigest(),trials=trials,bfs=slow)
    out=dict(checked=ck,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    lock=D/'independent.json'
    if rec:lock.write_text(json.dumps(out,indent=1)+'\n')
    assert json.loads(lock.read_text())['checked']==ck
    print(out)
if __name__=='__main__':main('--record'in sys.argv)
