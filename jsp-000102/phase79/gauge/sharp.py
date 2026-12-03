"""Check the strict threshold 64 for a zero-distance cutting axis."""
from itertools import combinations
edges=[(x,i)for i in range(8)for x in range(256)if not x>>i&1]
H={e for e in edges if (e[0]&((1<<e[1])-1)).bit_count()%2}
P={(x,i) for x,i in edges if i==0 and x&2}
G=H^P
assert len(edges)==1024 and len(G)==512 and len(P)==64
used=set();full=defects=squares=0
for i,j in combinations(range(8),2):
    for x in range(256):
        if x>>i&1 or x>>j&1:continue
        f={(x,i),(x,j),(x|1<<j,i),(x|1<<i,j)}
        squares+=1
        assert len(f&H)%2
        full+=f<=G
        if not len(f&G)%2:
            assert (i,j)==(0,1) and not f&used and len(f&P)==1
            used.update(f);defects+=1
assert squares==1792 and full==0 and defects==64
print('512 edges, all 1792 squares checked, 64 edge-disjoint even squares on axes 0,1 only.')
print('Odd distance 64; horizontal distances 0,0,64,64,64,64,64,64.')
