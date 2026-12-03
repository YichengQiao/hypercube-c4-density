"""Integer projection from an eleven-hole facet to four disjoint five-cubes."""
from pathlib import Path
from itertools import combinations,combinations_with_replacement,permutations
from collections import Counter
from functools import cache
from math import gcd
from hashlib import sha256
import json, gzip, argparse, time
D=Path(__file__).resolve().parent;J=D.parents[1]
Q5=J/'phase19/catalogue/five.json'
Q6={n:J/f'phase64/census/atlas{n}.json.gz' for n in [131,132]}
EX=J/'phase67/eleven-pairs/checked.json'

def vector_prices(hmax=11):
    rows=json.loads(Q5.read_bytes())['checked']['classes']
    high=[set() for _ in range(17)]
    for n,w,_ in rows:
        dirs=[((w>>(16*j))&65535).bit_count() for j in range(5)]
        assert sum(dirs)==n
        for j in range(5):
            high[16-dirs[j]].add(tuple(sorted(dirs[:j]+dirs[j+1:],reverse=True)))
    def local(weight,h):
        size=54-(16-h);ind=min(16,8+h)
        low=sum(x*min(max(size-i*ind,0),ind) for i,x in enumerate(weight))
        return max([low]+[sum(x*y for x,y in zip(weight,s)) for s in high[h]])
    weights=sorted({tuple(reversed(a)) for a in combinations_with_replacement(range(9),4) if gcd(*a)==1})
    splits=[t for t in combinations_with_replacement(range(hmax+1),4) if sum(t)==hmax]
    allcuts={}
    for w in weights:
        v=[local(w,t) for t in range(hmax+1)]
        allcuts[w]=max(sum(v[t] for t in cut) for cut in splits)
    return allcuts,high,local
def six_spectra():
    return {n:Counter(tuple(sorted(x.bit_count() for x in row[:6])) for row in json.loads(gzip.decompress(q.read_bytes()))['graphs']) for n,q in Q6.items()}
def main():
    a=argparse.ArgumentParser();a.add_argument('--record',action='store_true');args=a.parse_args()
    t=time.process_time();prices,high,local=vector_prices()
    # For any nonnegative price use four largest near counts, i.e. smallest four far counts.
    def verdict(z):
        since=[85-d for d in sorted(z)]
        if since[0]>43:return 'one'
        if sum(since[:4])>166:return 'four'
        if any(sum(a*b for a,b in zip(w,since))>cap for w,cap in prices.items()):return 'weighted'
        return 'retained'
    def first(z):
        near=[85-d for d in sorted(z)]
        return next(([list(w),sum(a*b for a,b in zip(w,near)),cap] for w,cap in sorted(prices.items()) if sum(a*b for a,b in zip(w,near))>cap),None)
    bank=six_spectra()
    result={}
    for n in (131,132):
        vectors={tuple(sorted(x+y for x,y in zip(a,b))) for a in bank[n] for b0 in bank[132] for b in set(permutations(b0))}
        tally=Counter(verdict(v) for v in vectors)
        result[n]=dict(totals=sorted(tally.items()),allowed=sorted(v for v in vectors if verdict(v)=='retained'),
            certificates=[[v,first(v)] for v in sorted(vectors) if verdict(v) in ('four','weighted')])
    controls=[]
    for row in json.loads(EX.read_bytes())['checked']['graphs']:
        dirs=[sum(x^y==1<<i for x,y in row['edges']) for i in range(7)]
        assert dirs[6]==35 and sum(dirs)==len(row['edges'])
        controls.append([dirs,verdict(dirs[:6]),first(dirs[:6])])
    assert all(v!='retained' for _,v,_ in controls)
    assert prices[(1,1,1,1)]==166
    data=dict(five_axis_values_by_edges={n:sorted(16-i for i,row in enumerate(high) if any(sum(v)+16-i==n for v in row)) for n in (55,56)},
              four_value_by_h=[local((1,1,1,1),h) for h in range(12)],price_count=len(prices),
              spectra=result,controls=controls,
              input_sha256={path.name:sha256(path.read_bytes()).hexdigest() for path in (Q5,*Q6.values(),EX)})
    data=json.loads(json.dumps(data));dest=D/'checked.json'
    if args.record:dest.write_text(json.dumps(dict(checked=data,cpu_seconds=round(time.process_time()-t,3)),separators=(',',':'))+'\n')
    else:assert json.loads(dest.read_bytes())['checked']==data
    print([(k,r['totals'],r['allowed']) for k,r in result.items()],controls,round(time.process_time()-t,3))
if __name__=='__main__':main()

