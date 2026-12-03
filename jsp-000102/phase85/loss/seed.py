from pathlib import Path
import sys,collections
from itertools import combinations
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parents[1]/'phase83'))
from audit83 import build
E=build()[0]
def keep(w):
    odd=0
    for e in w:odd^=E[e]
    c=(77-odd.bit_count())//2
    loss=[7-(odd&E[e]).bit_count()for e in w]
    m=sum(max(4,x)for x in loss)
    if m>c+24:return False
    B={x:0 for x in range(256)}
    for e in w:
        B[e//8]+=1
        B[e//8^(1<<(e%8))]+=1
    best=0
    for n in range(1,7):
        for U in combinations([x for x in B if B[x]>=2],n):
            links=[x*8+(x^y).bit_length()-1 for x,y in combinations(U,2)if(x^y).bit_count()==1]
            best=min(best,(sum(4-B[x]for x in U)-len(links)+2*len(set(links)&set(w))))
    return best==0
