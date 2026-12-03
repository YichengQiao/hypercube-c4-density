"""Ordered near quotas compatible with two far 132 sheets, before any gluing."""
from pathlib import Path
import sys,gzip,json,collections,hashlib,itertools,struct,resource,time
D=Path(__file__).resolve().parent;J=D.parents[1];L=D.parent/'near129'
def sha(x):return hashlib.sha256(x).hexdigest()
def read(p):return json.loads(gzip.decompress(p.read_bytes())if p.suffix=='.gz'else p.read_bytes())
def inputs():
    raw=gzip.decompress((L/'atlas.gz').read_bytes())
    assert sha(raw)==read(L/'atlas.json')['checked']['packed_sha']
    lo=[list(r[:7])for r in struct.iter_unpack('<8I',raw)]
    b=read(J/'phase64/census/atlas131.json.gz')['graphs']
    hi=[r[:7]for r in b if max(z.bit_count()for z in r[:6])==25]
    q=[r[1:]for r in read(J/'phase73/near246/screen.json')['checked']['remaining']if r[0]==37]
    return lo,hi,q
def sig(r):return tuple(sorted(u.bit_count()for u in r[:6]))[:5]
def check_quotas(q):
    # Independent recreation without the projected matching tests.
    spectra={tuple(sorted(x.bit_count()for x in r[:6]))for r in read(J/'phase64/census/atlas132.json.gz')['graphs']}
    keys=set()
    for x in spectra:
        for y in spectra:
            for p in set(itertools.permutations(y)):
                z=sorted(85-a-b for a,b in zip(x,p))
                if z[0]==37 and z[5]<=45 and sum(z[2:])<=170:
                    keys.add(tuple(z[1:]))
    assert sorted(keys)==list(map(tuple,q)) and len(keys)==9
def main(rec):
    t=time.process_time()
    lo,hi,quota=inputs()
    check_quotas(quota)
    count=collections.Counter();cells=[]
    def acc(bank):
        s=collections.Counter();v=collections.Counter()
        for g in bank:k=sig(g);s[k]+=1;v[k]+=g[6]//6
        return s,v
    a,va=acc(lo);b,vb=acc(hi)
    c=collections.Counter();d=collections.Counter()
    for x in sorted(a):
        for y in sorted(b):
            m=0
            for q,n in collections.Counter(tuple(sorted(u+v for u,v in zip(x,r)))for r in itertools.permutations(y)).items():
                if list(q)not in quota:continue
                m+=n
                c[q]+=a[x]*vb[y]*n//120;d[q]+=b[y]*va[x]*n//120
            cells.append([list(x),list(y),m])
    ck=dict(roots=[len(lo),len(hi)],volumes=[sum(va.values()),sum(vb.values())],cells=cells,
            q=[[*q,c[q],d[q]]for q in sorted(c)],root129=sum(c.values()),root131=sum(d.values()))
    out=dict(checked=ck,cpu_s=time.process_time()-t)
    if rec:(D/'domain.json').write_text(json.dumps(out,indent=1)+'\n')
    assert read(D/'domain.json')['checked']==ck
    print(ck['q']);print(ck['roots'],ck['root129'],ck['root131'])
if __name__=='__main__':main('--record'in sys.argv)
