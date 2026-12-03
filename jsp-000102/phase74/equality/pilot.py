"""Pilot for 247 ordinary edges, a 37-column with split 6+7, margins 104+106."""
import argparse,gzip,collections,json,hashlib,struct,itertools,resource,time
from pathlib import Path
D=Path(__file__).resolve().parent;J=D.parents[1]
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(gzip.decompress(p.read_bytes())if p.suffix=='.gz'else p.read_bytes())
def spec(g):return tuple(u.bit_count()for u in g[:6])
def targets():
    a,b=[{tuple(sorted(spec(r)))for r in read(J/f'phase64/census/atlas{n}.json.gz')['graphs']}for n in [131,132]]
    out=set()
    for x in a:
        for y in b:
            for p in set(itertools.permutations(y)):
                q=tuple(sorted(85-v-w for v,w in zip(x,p)))
                if q[0]==37 and q[-1]<=45 and sum(q[2:])<=170:out.add(q[1:])
    return out
def fetch(path):
    b=gzip.decompress(path.read_bytes())
    assert sha(b)==read(J/'phase73/sixwide/20.json')['checked']['output_hash']
    low=[list(r[:7])for r in struct.iter_unpack('<8I',b)if 26 in spec(r)]
    assert [r[:6]for r in low]==read(J/'phase73/min37/prisms.json.gz')['low']
    return low
frames=[]
for p in itertools.permutations(range(5)):
    frames.append((p,[sum(1<<i for i,j in enumerate(p)if x>>j&1)for x in range(32)]))
def orbit(h,s):
    pts=[x for x in range(32)if h>>x&1]
    for p,a in frames:
        v=tuple(s[d]for d in p)
        for t in range(32):yield sum(1<<(a[x]^t)for x in pts),v
def project(rows,k):
    cur=collections.defaultdict(collections.Counter);seen={};pats=collections.Counter();n=collections.Counter();v=collections.Counter();stab=collections.Counter()
    for r in rows:
        c=spec(r);assert c.count(32-k)==1 and 46080%r[6]==0
        d=c.index(32-k);h=0xffffffff^r[d];s=c[:d]+c[d+1:];key=tuple(sorted(s))
        n[key]+=1;v[key]+=r[6]//6;stab[46080//r[6]]+=1
        if (h,s)not in seen:
            letters=set(orbit(h,s));name=min(letters)
            for a in letters:seen[a]=name
        pats[seen[(h,s)]]+=r[6]//6
    fr=collections.Counter(seen.values())
    for (u,s),tag in seen.items():
        q,rem=divmod(pats[tag],fr[tag]);assert not rem
        cur[u][s]=q
    packed=dict(count=len(rows),labelled=sum(v.values()),
                spectra=[[*key,n[key],v[key]]for key in sorted(n)],
                stabilizer=sorted([k,v]for k,v in stab.items()),
                marked_charts=len(pats),labelled_charts=len(seen),hole_masks=len(cur))
    return n,v,cur,packed
def run(o):
    t=time.process_time();w=time.monotonic();p=D/'volume.json.gz'
    if o.source:
        low=fetch(o.source)
        if o.record:p.write_bytes(gzip.compress(json.dumps([r[6]for r in low]).encode(),mtime=0))
        assert read(p)==[r[6]for r in low]
    low=[r+[v]for r,v in zip(read(J/'phase73/min37/prisms.json.gz')['low'],read(p),strict=True)]
    high=[r for r in read(J/'phase64/census/atlas131.json.gz')['graphs']if 25 in spec(r)]
    na,va,ga,lo=project(low,6);nb,vb,gb,hi=project(high,7)
    quotas=targets()
    assert len(quotas)==18
    count=collections.defaultdict(collections.Counter)
    for a in na:
        for b in nb:
            for s,f in collections.Counter(tuple(sorted(x+y for x,y in zip(a,v)))for v in itertools.permutations(b)).items():
                assert s in quotas
                count[s]['root130']+=na[a]*vb[b]*f//120
                count[s]['root131']+=va[a]*nb[b]*f//120
                count[s]['oriented_labelled']+=va[a]*vb[b]*f//120
                count[s]['adaptive_root']+=min(na[a]*vb[b],va[a]*nb[b])*f//120
    rows=read(J/'phase73/near247/37.json.gz')['checked']['rows']
    jobs=[]
    for i,(h,_,q0,*q) in enumerate(rows):
        assert q0==37
        key=tuple(q);assert key in quotas
        h0,h1=sorted([sum(1<<j for j in range(32)if h>>(2*j+b)&1)for b in (0,1)],key=int.bit_count)
        assert (h0.bit_count(),h1.bit_count())==(6,7)
        n=sum(v*gb[h1][tuple(z-y for z,y in zip(q,x))] for x,v in ga[h0].items())
        if n:jobs.append([i,n]);count[key]['charts']+=1;count[key]['pairs']+=n
    cp=collections.Counter();spectrum=[]
    for k,z in sorted(count.items()):cp.update(z);spectrum.append(dict(quota=[37,*k],**z))
    checked=dict(prisms=[lo,hi],quota_count=len(quotas),n_chart=len(rows),total=dict(cp),by_quota=spectrum)
    r=dict(checked=checked,cpu_s=time.process_time()-t,wall_s=time.monotonic()-w,peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    if o.record:
        (D/'pilot.json').write_text(json.dumps(r,indent=1)+'\n')
        (D/'jobs.json.gz').write_bytes(gzip.compress(json.dumps(jobs,separators=(',',':')).encode(),mtime=0))
    assert read(D/'pilot.json')['checked']==checked and read(D/'jobs.json.gz')==jobs
    print(lo,hi,dict(cp),r['cpu_s'],r['peak_kib'])
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--source',type=Path);a.add_argument('--record',action='store_true')
    run(a.parse_args())
