"""Independent geometric witnesses. Neither asserts graph density."""
from collections import Counter
import sys
def counts(word):
    deg=Counter()
    F=set()
    for e in word:
        x,i=divmod(e,8)
        assert x<256 and i!=7 and not (x>>i)&1
        deg[x]+=1;deg[x^(1<<i)]+=1
    if max(deg.values())>3:return
    for e in word:
        x,i=divmod(e,8)
        for j in range(8):
            if j!=i:F.symmetric_difference_update([(x&~(1<<j),min(i,j),max(i,j))])
    dirs=[sum(j in (a,b)for _,a,b in F)for j in range(8)]
    if min(dirs[:7])<=5:return
    n=sum(e>=1024 for e in word)
    assert len(set(word))==15 and len(F)==57 and dirs[7]==5
    return [min(n,15-n),dirs]
def search(f):
    for l in open(f):
        w=list(map(int,l.split()));q=counts(w)
        if q:print(f,w,q);return
def check():
    a=[1025,1035,1040,1050,1051,1100,1101,1116,1117,1,11,16,26,27,0]
    b=[1026,1034,1059,1060,1067,1068,1193,2,10,35,36,43,0,1,11]
    assert counts(a)==[6,[17,13,17,13,17,17,15,5]]
    assert counts(b)==[7,[7,21,15,21,15,15,15,5]]
    print('geometric controls', counts(a),counts(b))
if __name__=='__main__':
    check()
    for f in sys.argv[1:]:search(f)
