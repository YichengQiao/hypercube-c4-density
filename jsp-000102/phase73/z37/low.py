"""Independent distance-code test and physical check of all 209 normalized low prisms."""
from core import data
import itertools
def low():
    h=[0,15,22,25]
    init={tuple(sorted(t^sum(((x>>i)&1)<<p[i]for i in range(5))for x in h))
        for p in itertools.permutations(range(5))for t in range(32)}
    codes={u for u in itertools.combinations(range(32),4) if all((a^b).bit_count()>=3 for a,b in itertools.combinations(u,2))}
    assert codes==init and len(init)==120
    rows=list(data());assert len(rows)==209
    for row in rows:
        assert [w.bit_count()for w in row]==[20]*5+[28]
        on=lambda x,i:(row[i]>>((x%(1<<i))|((x>>(i+1))<<i)))&1
        for x in range(64):
            for i,j in itertools.combinations(range(6),2):
                if not x & ((1<<i)|(1<<j)):
                    assert not(on(x,i)*on(x,j)*on(x^2**i,j)*on(x^2**j,i))
    print(len(init),'possible four-site sets;',len(rows),'physical prisms')
if __name__=='__main__':low()
