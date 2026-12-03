"""Verify concrete word, directional and syndrome metadata. Pure Python."""
import json,gzip,hashlib,itertools,time
from pathlib import Path
P=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def run():
    if not __debug__:raise RuntimeError('no -O')
    t=time.process_time()
    geom=json.loads((P/'geometry.json').read_bytes())['checked']
    data=gzip.decompress((P/'words.gz').read_bytes())
    rows=data.splitlines(keepends=True)
    assert len(rows)==geom['n'] and sha(data)==geom['sha256'] and rows==sorted(set(rows))
    dirs=[0]*8
    side=[0]*8
    slots={}
    n=0
    for i,j in itertools.combinations(range(8),2):
        for v in range(256):
            if (v>>i|v>>j)&1:continue
            z=1<<n;n+=1
            for e in (8*v+i,8*v+j,8*(v^(1<<i))+j,8*(v^(1<<j))+i):
                slots[e]=slots.get(e,0)|z
            dirs[i]|=z;dirs[j]|=z
            for d in range(8):
                if v>>d&1:side[d]|=z
    assert n==1792 and len(slots)==1024 and all(s.bit_count()==7 for s in slots.values())
    allowed={(a,x)for a,x,*r in geom['rows'] if r[0] and r[0][-1]}
    for line in rows:
        W=set(map(int,line.split()));D=0;lengths=[0]*8
        assert len(W)==len(line.split())==15
        for e in W:
            D ^= slots[e];lengths[e%8]+=1
        assert D.bit_count()==53 and max((D&slots[e]).bit_count()for e in W)<=6
        L=[(q&D).bit_count()for q in dirs]
        assert min(L)==7
        ok=False
        for d in range(8):
            if L[d]==7 and lengths[d]==1:
                a=(side[d]&D).bit_count()
                x=sum(bool(e//8>>d&1)for e in W)
                ok|=(a,x)in allowed or (46-a,14-x)in allowed
        assert ok
    q=json.loads((P/'checked.json').read_bytes())['checked']
    count=0;total=[0]*5
    for v in q['batches']:
        assert v['start']==count
        assert sha(b''.join(rows[count:count+v['words']]))==v['input']
        count+=v['words'];total[0]+=v['words'];total[1]+=v['labels']
        for k,d in enumerate((6,18,30),2):total[k]+=v[str(d)]['labels']
    assert total==q['total'] and count==len(rows)
    assert sum(row[1]for row in q['remaining'])==total[-1]
    print(total,time.process_time()-t)
if __name__=='__main__':run()
