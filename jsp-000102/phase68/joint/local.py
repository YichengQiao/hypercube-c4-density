"""Price a single four-dimensional horizontal section at its actual hole addresses."""
from collections import defaultdict
from itertools import combinations, permutations
from math import comb
import json,sys,time
import check
D=check.D
def symmetries():
    for p in permutations(range(4)):
        bit=[sum(1<<p[j] for j in range(4) if x>>j&1) for x in range(16)]
        for b in range(16):
            yield [1<<(y^b) for y in bit]
def tables():
    hi=[set(),set()]
    for n,w,_ in json.loads(check.Q5.read_bytes())['checked']['classes']:
        for j in range(5):
            hi[n-55].add(65535^(w>>(j*16)&65535))
    maps=list(symmetries());below=[]
    for bucket in hi:
        images=set()
        for m in bucket:
            if m in images:continue
            pts=[k for k in range(16) if m>>k&1]
            images.update(sum(mp[k] for k in pts) for mp in maps)
        below.append(images)
    q2=[]
    for x in range(16):
      for i,j in combinations(range(4),2):
        a,b=1<<i,1<<j
        if x&(a|b):continue
        q2.append(((1<<x)|(1<<(x^a))|(1<<(x^b))|(1<<(x^a^b)),
             (1<<x)|(1<<(x^a^b)),(1<<(x^a))|(1<<(x^b))))
    edge=[(1<<x)|(1<<(x^1<<i)) for x in range(16) for i in range(4) if not x>>i&1]
    cap=[]
    for m in range(65536):
        n=m.bit_count()
        e=sum(m&q!=0 for q in edge)
        # A face whose four slots are incident to holes needs two missing copies;
        # with three incident slots one missing copy is necessary. Each physical
        # slot lies in three Q2s. Count the resulting integer deficit.
        loss=0
        for sq,diag,anti in q2:
            z=m&sq
            if z&diag==diag or z&anti==anti:loss+=2
            elif z.bit_count()==2:loss+=1
        v=56 if m in below[1] else 55 if m in below[0] else 54
        cap.append(min(v-(16-n),32+e-(loss+2)//3,48))
    return cap
if __name__=='__main__':
    a=tables();print([(n,max(v for i,v in enumerate(a) if i.bit_count()==n)) for n in range(12)])

