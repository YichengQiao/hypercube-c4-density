from pathlib import Path
import gzip,json,itertools
D=Path(__file__).resolve().parent;J=D.parents[1]
def read(f):return json.loads(gzip.decompress((J/f).read_bytes()))
def near():
    code=read('phase69/near248/classes.json.gz')
    entries=read('phase69/near248/catalogue.json.gz')['checked']['representatives']
    for chart,word,size in entries:
        holes,quota,_=code[chart]
        E=int(word,16);s=[[0]*6 for _ in range(2)]
        for x in range(64):
            for i in range(6):
                if x>>i&1:continue
                k=(x%2**i)+((x>>(i+1))<<i)
                for g in s:
                    if E&1:g[i]|=1<<k
                    E>>=1
        assert not E and quota==[sum(g[i].bit_count()for g in s)for i in range(6)]
        yield int(holes,16),quota,s
def count(g):return sum(x.bit_count()for x in g)
def charts(n):
    return [s[:6]for s in read(f'phase64/census/atlas{n}.json.gz')['graphs']]
