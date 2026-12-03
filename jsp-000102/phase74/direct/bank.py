from run import *
from itertools import permutations
from collections import defaultdict
def bank(charts,verbose=False):
 b=defaultdict(list)
 for n in [131,132]:
    atlas=json.loads(gzip.decompress((J/f'phase64/census/atlas{n}.json.gz').read_bytes()))['graphs']
    for r in atlas:
        t=tuple(sorted(k.bit_count()for k in r[:6]))
        b[t].append(r[:7])
 types=defaultdict(set)
 for q in charts:
   for t in b:
    if sum(t)!=132:continue
    for s in set(permutations(t)):
        u=tuple(85-a-x for a,x in zip(q,s))
        k=tuple(sorted(u))
        if k in b: types[k].add(u);types[t].add(s)
 allseeds=[];mass=0;allowed=[]
 for k,subset in sorted(types.items()):
    n=len(set(permutations(k)));vol=sum(r[6]for r in b[k])
    assert vol%n==0
    add=len(subset)*vol//n
    if verbose:print(k,len(b[k]),len(subset),n,add)
    mass+=add;allseeds+=b[k];allowed+=sorted(subset)
 return allseeds,allowed,mass
def charts():
 q=[r[1:6]+r[:1] for r in json.loads((D/'out1.json').read_text())['checked']['rows']]
 return q
def three(q):return sum(x%2==0 for x in q)>=3
if __name__=='__main__':
 for group in [[q for q in charts()if three(q)]]+[[q]for q in charts()if not three(q)]:
    a,s,n=bank(group)
    print(group,len(a),len(s),n)
