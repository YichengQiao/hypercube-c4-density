"""Ordered far spectra and populations for a facet of profile A."""
import itertools,collections,json,sys,gzip
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
def graph(n):
    return json.load(gzip.open(J/f'phase64/census/atlas{n}.json.gz'))['graphs']
def counts(n):
    f=collections.Counter()
    for g in graph(n):
        s=tuple(sorted(a.bit_count()for a in g[:6]))
        f[s]+=g[6]
    loc={}
    for s,m in f.items():
        order=set(itertools.permutations(s))
        assert m%len(order)==0
        for q in order:loc[q]=m//len(order)
    return loc
def collect(n=131):
    a,b=counts(132),counts(n)
    group=collections.defaultdict(list)
    for x in sorted(a):
        for y in sorted(b):
            if x[5]+y[5]!=48:continue
            q=tuple(85-u-v for u,v in zip(x,y))
            if min(q)<37 or max(q)>45 or list(q[:5])!=sorted(q[:5]) or sum(q[1:5])>170:continue
            group[q].append((x,y,a[x],b[y]))
    return dict(sorted(group.items()))
if __name__=='__main__':
    for i,(q,rows) in enumerate(collect().items()):
        print(i,q,len(rows),*map(sum,list(zip(*rows))[2:]))
