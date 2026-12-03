"""Independent square and saturation tests, with an exact marked-isometry quotient."""
from pathlib import Path
import gzip,hashlib,json,sys,time,itertools,collections,resource
N=Path(__file__).resolve().parent
def read(p):return json.loads(p.read_bytes())
def sha(p):return hashlib.sha256(p).hexdigest()
def pack(s):return ('\n'.join(' '.join(map(str,v))for v in s)+'\n').encode()if s else b''
def edge(x,d):return 7*(x&~(1<<d))+d
def ids(v):
    h=v[0];return {edge(x,6)for x in range(64)if not(h>>x&1)} | {
        edge(x,d)for x in range(128)for d in range(6)if not(x>>d&1)
        and v[1+6*(x>>6)+d]>>((x%(1<<d))+(((x%64)>>(d+1))<<d))&1}
all_edges={edge(x,d)for x in range(128)for d in range(7)}
faces=[{edge(x,i),edge(x,j),edge(x^(1<<j),i),edge(x^(1<<i),j)}for x in range(128)for i in range(7)for j in range(i)if not(x>>i&1 or x>>j&1)]
assert len(faces)==672 and len(all_edges)==448
def packrow(es):
    rows=[(1<<64)-1]+[0]*18
    for u in es:
        x,d=divmod(u,7)
        if d==6:rows[0]-=1<<x
        else:
            j=(x%64)%(1<<d)+(((x%64)>>(d+1))<<d)
            rows[1+6*(x>>6)+d]|=1<<j
            rows[13+d]+=1
    return tuple(rows)
motions=[]
for p in itertools.permutations(range(5)):
    p=tuple(p)+(5,6)
    move=[sum(1<<p[j]for j in range(7)if x>>j&1)for x in range(128)]
    motions.append((p,move))
def canon(v,es):
    holes=[i for i in range(64) if v[0]>>i&1]
    x=sum(1<<j for j in range(5)if sum(i>>j&1 for i in holes)>6)
    counts=sorted(v[13:18])
    best=None;aut=0
    for p,move in motions:
        if any(counts[p[i]]!=v[i+13]for i in range(5)):continue
        if best and sum(1<<move[x^i]for i in holes)>best[0]:continue
        for t in [0,64]:
            e=[edge(move[(u//7)^x]^t,p[u%7])for u in es]
            key=packrow(e)
            if not best or key<best:best=key;aut=0
            aut+=key==best
    assert best and aut
    return best,aut
def main(rec):
    t=time.process_time()
    src=gzip.decompress((N/'raw.txt.gz').read_bytes())
    assert sha(src)==read(N/'generation.json')['checked']['sha']
    seen={};freq=collections.Counter()
    for line in src.splitlines():
        v=tuple(map(int,line.split()));es=ids(v);h=v[0]
        assert v==packrow(es)and len(es)==299 and sum(v[13:])==248 and v[-1]==38<min(v[13:18])
        assert (h%(1<<32)).bit_count()==6 and (h>>32).bit_count()==7
        live=all_edges-es;hist=[0]*5
        for f in faces:
            guard=f-es
            hist[4-len(guard)]+=1
            assert guard
            if len(guard)==1:live.difference_update(guard)
        assert all(q%7==6 for q in live)and len(live)<=1
        split=sum(d%7<5 and not((d//7)>>5&1) for d in es)
        assert split in [103,104]
        key,aut=canon(v,es)
        tag=(split,tuple(sorted(v[13:18])),len(live),aut,sum(hist[::2]))
        if key in seen:assert seen[key]==tag
        seen[key]=tag;freq[key]+=1
    hist=collections.Counter(seen.values())
    rows=[(a,list(q),i,j,k,n)for(a,q,i,j,k),n in sorted(hist.items())]
    out=pack(sorted(k for k,v in seen.items()if not v[2]))
    allout=pack(sorted(seen))
    ck=dict(raw=len(src.splitlines()),orbits=len(seen),saturated=len(out.splitlines()),stats=rows,full=sha(allout),saturated_sha=sha(out),multiplicity=sorted(collections.Counter(freq.values()).items()))
    info=json.loads(json.dumps(dict(checked=ck,cpu_s=time.process_time()-t,peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)))
    lock=N/'physical.json'
    if rec:
        lock.write_text(json.dumps(info,indent=1)+'\n')
        (N/'all.txt.gz').write_bytes(gzip.compress(allout,mtime=0))
        (N/'near.txt.gz').write_bytes(gzip.compress(out,mtime=0))
    assert read(lock)['checked']==info['checked']
    assert gzip.decompress((N/'all.txt.gz').read_bytes())==allout
    assert gzip.decompress((N/'near.txt.gz').read_bytes())==out
    print({i:k for i,k in ck.items()if i!='stats'},info['cpu_s'])
if __name__=='__main__':main('--record'in sys.argv)
