"""Local capacities for both marked light coordinates of a 247-edge near shore."""
from near247 import D, SOURCE, table, digest
from collections import Counter,defaultdict
from itertools import permutations,chain
from functools import cache
import argparse,json,time
caps=D.parents[1]/'phase63/transfer/caps.txt'

@cache
def index(i,j):
    rem=[d for d in range(6) if d not in (i,j)]
    return [(int(x>>i&1)+2*int(x>>j&1),sum((x>>d&1)<<r for r,d in enumerate(rem))) for x in range(64)]

def generate():
    prices=list(map(int,caps.read_text().splitlines()[3].split()))
    assert len(prices)==65536
    groups=table(SOURCE/'frontier.json.gz')['checked']['spectra']
    dom=defaultdict(set)
    for minimum in [39,40]:
        points=table(SOURCE/f'rows-{minimum}.json.gz')['checked']['rows']
        for block in groups:
            if block['near'][0]!=minimum:continue
            for id in chain.from_iterable(block['remaining_ids'].values()):
                _,h,*count=points[id]
                sites=[x for x in range(64) if int(h,16)>>x&1]
                assert len(sites)==12
                sides=[]
                for b in range(6):
                    w=sum(x>>b&1 for x in sites)
                    if w in (4,5,7,8):sides.append((b,int(w>6)))
                for (i,s),(j,t) in permutations(sides,2):
                    ids=index(i,j);H=[0]*4
                    for x in sites:
                        quadrant,slot=ids[x]
                        H[quadrant^(s+2*t)]|=1<<slot
                    k=[m.bit_count() for m in H]
                    key=(*k,count[i],count[j])
                    ceiling=tuple(prices[v] for v in H)+tuple(16+(H[x]|H[y]).bit_count() for x,y in [(0,1),(2,3),(0,2),(1,3)])
                    dom[key].add((ceiling,tuple(H),tuple(c for d,c in enumerate(count) if d not in (i,j))))
    assert len(dom)==74
    return dom

def queries(row):
    _,k,e,p=row
    for i in range(3):
        j,l=[d for d in range(3) if i!=d]
        ix=[x for x in range(8) if (x>>i)&1]
        def group(d):
            start=[x for x in range(8) if (x>>d)&1==0]
            return tuple(c for x,c in zip(start,p[d],strict=True) if x>>i&1)
        a=group(j);b=group(l)
        key=tuple(k[x] for x in ix)+(sum(a),sum(b))
        cost=tuple(e[x] for x in ix)+a+b
        if sum(cost)==247:yield i,key,cost
        else:assert sum(cost)==246

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true')
    a=ap.parse_args();start=time.process_time()
    dom=generate();boards=table(D/'base.json.gz');passed=[]
    cheap=json.loads((D/'base-marked.json').read_bytes())['checked']['remaining_row_ids']
    @cache
    def count(key,cost):
        return sum(all(u>=v for u,v in zip(budget,cost,strict=True)) for budget,_,_ in dom[key])
    for i in cheap:
        if all(count(q,c)>0 for axis,q,c in queries(boards[i])):passed.append(i)
    par=set(json.loads((D/'parity.json').read_bytes())['checked']['ids'])
    joint=sorted(set(passed)&par)
    types=Counter(tuple(boards[i][0]) for i in joint)
    result=dict(input_sha={f.name:digest(f) for f in (D/'base.json.gz',D/'parity.json',D/'base-marked.json',caps)},
                physical_pass=passed,parity_and_physical=joint,types=sorted([list(k),v] for k,v in types.items()))
    dest=D/'geometry247.json'
    if a.record:dest.write_text(json.dumps(dict(checked=result,cpu_s=round(time.process_time()-start,3)),indent=1)+'\n')
    else:assert result==json.loads(dest.read_bytes())['checked']
    print(len(passed),len(joint),result['types'])
if __name__=='__main__':main()
