"""Construct and square-check a full-cube example with the indicated even faces."""
import json
import sys
from pilot import HERE,T,F,even,p
from tables import factors

def run():
    allfaces=[set(f) for f in F]
    # This signing has odd occupancy on every square. T puts it in row 8.
    base={e for e in p.edges if ((e//8)&((1<<(e%8))-1)).bit_count()%2==0}
    assert all(len(s&base)%2==1 for s in allfaces)
    initial=base^T
    def full(g):return sum(allfaces[j]<=g for j in even)
    g=set(initial);flips=[]
    while full(g):
        now=full(g)
        choices=[(full(g^set(p.star(v))),v) for v in range(256)]
        n,v=min(choices);assert n<now
        g.symmetric_difference_update(p.star(v));flips.append(v)
    def summary(edges):
        counts=[len(s&edges) for s in allfaces]
        assert [i for i,k in enumerate(counts) if k%2==0]==even
        return {'edges':len(edges),'face_histogram':[counts.count(i) for i in range(5)]}
    ans={'toggle_physical_vertices':flips,'before':summary(initial),'after':summary(g)}
    assert ans['before']['face_histogram'][-1]>0 and ans['after']['face_histogram'][-1]==0
    rows=factors(json.loads((HERE/'min8.json').read_bytes())['settings'])
    ans['score']=sum(t[sum(int(e in g)<<j for j,e in enumerate(scope))] for scope,t,*_ in rows)
    assert ans['score']<=0
    return ans
if __name__=='__main__':
    result=run()
    if '--record' in sys.argv:(HERE/'control.json').write_text(json.dumps(result,indent=2)+'\n')
    else:assert result==json.loads((HERE/'control.json').read_bytes())
    print(result)
