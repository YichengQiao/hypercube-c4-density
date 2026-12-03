from spec import *
import math
def count(q,sizes):
    req=tuple(85-x for x in q)
    sums=[0,0];n=collections.Counter()
    for a,fr in sizes[0].items():
        for v in set(itertools.permutations(a)):
            b=tuple(sorted(y-x for x,y in zip(v,req)))
            if b not in sizes[1]:continue
            sums[0]+=fr*64*math.prod(math.factorial(z) for z in collections.Counter(a).values())
            sums[1]+=sizes[1][b]*64*math.prod(math.factorial(z)for z in collections.Counter(b).values())
            n[min(b)]+=1
    return sums,n
def high():
    x=collections.Counter()
    for a in range(18,21):
        x.update({tuple(map(int,k.split('-'))):n for k,n in json.loads((D.parent/'sixwide'/f'{a}.json').read_bytes())['checked']['spectra'].items()})
    x.update({tuple(map(int,k.split('-'))):n for k,n in json.loads((J/'phase72/min21/build.json').read_bytes())['checked']['hist'].items()})
    return [spectra(132),x]
if __name__=='__main__':
    a,b=high();f=spectra(131)
    for q in [(37,41,41,43,43,43),(37,41,41,41,43,45),(37,41,42,42,43,43)]:
        print(q,count(q,[a,b]),count(q,[f,f]))
