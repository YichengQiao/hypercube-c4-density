"""Independent physical check of the 26-unit lower bound."""
from collections import Counter
from itertools import combinations
if not __debug__:raise RuntimeError("Use with assertions enabled")
T={0,132,136}
def address(x,a):return 8*(x&~(1<<a))+a
edges={address(x,a) for x in range(256) for a in range(8)}
H=set()
for e in edges:
    x,a=divmod(e,8)
    if (((x%(1<<a)).bit_count()%2) ^ (x in T) ^ ((x^(1<<a)) in T)):
        H.add(e)
W={0,1,7,1026,1027}
assert W<=H
G=H-W
D=V=F=0
L=Counter()
for i,j in combinations(range(8),2):
    for x in range(256):
        if x&((1<<i)|(1<<j)):continue
        S={address(x,i),address(x,j),address(x^(1<<i),j),address(x^(1<<j),i)}
        assert len(S)==4 and len(S&H)%2==1 and len(S&G)<=3
        F+=1
        if len(S&G)%2==0:
            D+=1
            V+=int(j==7)
            for e in S:L[e]+=1+int(j==7)
assert (len(edges),F,D,V)==(1024,1792,23,3)
assert L[7]==6 and all(L[e]<=5 for e in edges-{7})
assert {e for e in edges if L[e]>=5}==W
assert sum(L[e] for e in W)==D+V==26
print(dict(source=len(H),target=len(G),even=D,crossing=V,required=D+V,
           weights={e:L[e] for e in sorted(W)}))
