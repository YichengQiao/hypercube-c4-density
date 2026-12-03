"""Make two complete far banks and all ordered complementary quotas."""
from inspect75 import *
import struct,math
J=N.parents[1]
def graph(n):return json.loads(gzip.decompress((J/f'phase64/census/atlas{n}.json.gz').read_bytes()))['graphs']
def volume(rows):
    counts=collections.Counter()
    for v in rows:counts[tuple(sorted(k.bit_count()for k in v[:6]))]+=v[6]
    out={}
    for key,n in counts.items():
        spec=set(itertools.permutations(key))
        assert not n%len(spec)
        for u in spec:out[u]=n//len(spec)
    return out
def run(raw,d,rec):
    t=time.process_time()
    lo=raw.read_bytes()
    assert sha(lo)==read(J/'phase73/opposite/check/inputs.json')['checked']['hash']['130b']
    h={j:graph(j)for j in [131,132]}
    sizes={k:volume(v)for k,v in h.items()}
    sizes[130]=volume(struct.iter_unpack('<8I',lo))
    near=gzip.decompress((N/'near.txt.gz').read_bytes())
    assert sha(near)==read(N/'physical.json')['checked']['saturated_sha']
    groups=collections.defaultdict(list)
    for row in near.splitlines():
        v=list(map(int,row.split()))
        groups[tuple(v[13:])].append(v)
    ck={}
    for typ,n in [('m',132),('b',131)]:
        root=d/typ;root.mkdir(exist_ok=True,parents=True)
        files={}
        def save(f,b):
            files[f]=sha(b);(root/f).write_bytes(b)
        save('130b',lo if n==132 else b''.join(struct.pack('<8I',*r[:7],0)for r in h[n]))
        save('132',pack([r[:7]for r in h[n]]))
        shapes=[]
        for i,(q,rows)in enumerate(sorted(groups.items())):
            need=[85-u for u in q]
            opts=[]
            for v,weight in sizes[n].items():
                opp=tuple(x-y for x,y in zip(need,v))
                if opp not in sizes[262-n]:continue
                other=sizes[262-n][opp]
                if n==131 and (weight,v)>(other,opp):continue
                opts.append([other,*v,*sorted(opp)])
            opts.sort();save(str(i),pack([need,*rows]));save('s'+str(i),pack(opts))
            weights=[[sizes[n][tuple(r[1:7])],r[0]]for r in opts]
            shapes.append(dict(q=list(q),n=len(rows),s=len(opts),pop=weights))
            print(typ,i,len(rows),len(opts),max(r[0] for r in opts),2*len(rows)*sum(sum(v)for v in weights))
        ck[typ]=dict(sha=files,shapes=shapes)
    obj=dict(checked=ck,cpu_s=time.process_time()-t)
    path=N/'domain.json.gz'
    if rec:path.write_bytes(gzip.compress(json.dumps(obj).encode(),mtime=0))
    assert json.loads(gzip.decompress(path.read_bytes()))['checked']==ck
if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]),'--record'in sys.argv)
