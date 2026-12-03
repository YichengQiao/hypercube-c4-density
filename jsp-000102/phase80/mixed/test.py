"""Necessary witnesses for directions 0,1,2 of a tied mixed ten pair."""
from itertools import combinations,product
from collections import Counter
def links(T):return sum((x^y).bit_count()==1 for x,y in combinations(T,2))
def threes(k):
    pool=[a for a in range(1,64)if not a>>k&1]
    for t in combinations(pool,3):
        e=links(t); q=sum((1<<i)in t for i in range(3))
        if e+q>=3:yield frozenset(t),12-e-q-3
def run():
    choices=[list(threes(i)) for i in range(3)]
    count=Counter()
    for rows in product(*choices):
        if any(u+v>8+2*len(A&B)for (A,u),(B,v) in combinations(rows,2)):continue
        U=set.union(*(set(A)for A,_ in rows))
        freq=sorted((sum(x in A for A,_ in rows)for x in U),reverse=True)
        if 2*sum(freq[:4])<sum(u for _,u in rows):continue
        count[len(U)]+=1
        if count[len(U)]==1:print(rows)
    assert list(map(len,choices))==[49]*3 and not count
    return 49**3
if __name__=='__main__':run()
