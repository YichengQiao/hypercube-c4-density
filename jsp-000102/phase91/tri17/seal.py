from advanced import *
import struct
B=struct.Struct('<BhBHHIB')
size=532236
def digest(b):return hashlib.sha256(b).hexdigest()
def seal(t):
    w=W(t);s=bytearray(size*B.size)
    assert len(w)==size
    cfgs=[];hist=[];r=set(range(size))
    cases=load(T/'mirror.gz')
    for i,k in cases:assert sparse(w[i])==k;r.remove(i)
    rounds=[t/f'b{i}.gz' for i in range(27)]
    rounds+=sorted(t.glob('p*.gz'),key=lambda f:int(f.stem[1:]))
    for file in rounds:
        d=load(file);c,rows,tail=d['checked']
        assert all(i in r for i,_ in rows)
        assert tail==[i for i,a in rows if not fuse.good(c,a)]
        hist.append([file.stem,c,len(rows),len(tail),d['cpu']])
        if len(rows)==len(tail):continue
        if c not in cfgs:cfgs.append(c)
        plan=cfgs.index(c)+1
        for i,a in rows:
            if fuse.good(c,a):
                r.remove(i)
                B.pack_into(s,B.size*i,plan,*a[:6])
    extra=[[i,sparse(w[i])] for i in sorted(r) if sparse(w[i])!=8]
    left=sorted(r-set(i for i,_ in extra))
    counts=Counter(row[0]for row in B.iter_unpack(s))
    nodes=sum(row[5]for row in B.iter_unpack(s))
    led=dict(shards=hist,plans=cfgs,sparse=extra,left=left,decisions=[counts[i]for i in range(len(cfgs)+1)],
             sha=digest(s),nodes=nodes)
    (T/'scores.gz').write_bytes(gzip.compress(s,mtime=0))
    (T/'scores.json').write_text(json.dumps(led,indent=1)+'\n')
    print(led['decisions'],left,'nodes',nodes,'cpu',sum(h[-1]for h in hist))
def read():
    a=gzip.decompress((T/'scores.gz').read_bytes())
    q=json.loads((T/'scores.json').read_bytes())
    assert digest(a)==q['sha'] and len(a)==B.size*size
    bins=[[] for _ in q['decisions']];nodes=0
    for i,(p,*r)in enumerate(B.iter_unpack(a)):
        assert not p or fuse.good(q['plans'][p-1],r+[0,1])
        bins[p].append(i);nodes+=r[4]
    assert q['nodes']==nodes and q['decisions']==list(map(len,bins))
    assert sorted([i for i,k in load(T/'mirror.gz')+q['sparse']]+q['left'])==bins[0]
    return q,bins,a
if __name__=='__main__':seal(Path(sys.argv[1]))
