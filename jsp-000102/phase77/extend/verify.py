from pathlib import Path
from itertools import combinations
import json,time,sys
D=Path(__file__).resolve().parent
def verify():
    bottom=bytes.fromhex((D/'source.txt').read_text().split()[-1])
    e,z=(D/'better.txt').read_text().splitlines()[-1].split()
    t=bytes.fromhex(z)
    assert len(t)==len(bottom)==128
    table=[(a&127)|(b&128) for a,b in zip(bottom,t)]+list(t)
    G=set()
    for x,row in enumerate(table):
        for d in range(8):
            if row>>d&1:
                y=x^(1<<d)
                assert table[y]>>d&1
                G.add(tuple(sorted((x,y))))
    assert len(G)==int(e)
    hist=[0]*5
    for i,j in combinations([1<<d for d in range(8)],2):
        for x in range(256):
            if x&(i|j):continue
            k=sum(a in G for a in [(x,x+i),(x,x+j),(x+i,x+i+j),(x+j,x+i+j)])
            hist[k]+=1
    assert sum(hist)==1792 and not hist[4]
    m={}
    def dfs(x,s):
        for d in range(7):
            y=x^(1<<d)
            if not (bottom[x]&t[x])>>d&1 or y in s:continue
            s.add(y)
            if y not in m or dfs(m[y],s):
                m[y]=x
                return True
        return False
    for x in range(128):
        if x.bit_count()%2==0:dfs(x,set())
    cross=sum(a>>7 for a in t)
    assert cross==128-len(m)
    pairs=''.join(f'{a} {b}\n' for a,b in sorted(G))
    if '--write' in sys.argv:(D/'paired.edges').write_text(pairs)
    assert (D/'paired.edges').read_text()==pairs
    return dict(edges=len(G),squares=hist,opposite=len(G)-cross-298,crossing=cross,
                crossing_edits=sum((a^b)>>7 for a,b in zip(bottom,t)),
                matching=len(m),columns=[sum(bool(x>>d&1)for x in table)//2 for d in range(8)])
if __name__=='__main__':
    if not __debug__:raise RuntimeError("no -O")
    print(json.dumps(verify(),indent=2))
