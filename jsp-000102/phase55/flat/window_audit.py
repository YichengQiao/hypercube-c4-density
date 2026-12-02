"""Independent physical lower bound for exactly five inexpensive Q5 facets in the new P6 window."""
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from collections import Counter,defaultdict
import json,resource,sys,time
from flat import old,HERE,J
sys.path.insert(0,str(J/'phase18/geometry'))
import six
LIMIT=583326475086958;C=80000000000000
def inspect():
    _,roots,price=six.catalogue();score=six.four_scores()
    def cuts(n,k):
        return [s for normals in combinations(range(n),n-k) for s in old.geometry(n,normals)]
    facets=[e for v,e in cuts(6,5)]; low_on={w:p for w,p in price.items() if p<=LIMIT-7*C}
    traces=[e for v,e in cuts(5,4)]
    # Preproject these exact physical lookups to byte tables.
    def fast(idx):
        groups=[];active={}
        for j,e in enumerate(idx):active.setdefault(e//8,[]).append((e%8,j))
        for slot,pairs in active.items():
            table=[sum((z>>i&1)<<j for i,j in pairs) for z in range(256)]
            groups.append((slot*8,table))
        return lambda w:sum(t[(w>>s)&255] for s,t in groups)
    pick=[fast(f) for f in traces]
    extract4=[fast(e) for v,e in cuts(6,4)]
    bycut=[defaultdict(list) for f in traces]
    for w,p in low_on.items():
        for j,f in enumerate(pick):bycut[j][f(w)].append(w)
    def extension_table(e):
        tabs=[]
        for j in range(0,len(e),8):
            slots=e[j:j+8];tabs.append([old.lift(x,slots) for x in range(1<<len(slots))])
        return lambda w:sum(t[(w>>(8*j))&255] for j,t in enumerate(tabs))
    em=[extension_table(e) for e in facets];fm=[sum(1<<x for x in e) for e in facets]
    full=(1<<192)-1
    @lru_cache(None)
    def lower(x,free):
        a=free;best=C
        while True:
            best=min(best,score.get(x|a,C))
            if not a:return best
            a=(a-1)&free
    counts=Counter();smallest={}; total_budget=LIMIT-7*C
    def terminal(w,mask,pairs):
        counts['covered_'+str(pairs)]+=1
        free=full^mask
        assert free.bit_count()==(11 if pairs==0 else 4)
        val=sum(lower(f(w),f(free)) for f in extract4)
        smallest[pairs]=min(smallest.get(pairs,10**40),2*val)
        if 2*val>LIMIT:return
        counts['weak_'+str(pairs)]+=1
        # Resolve the physical assignments over the common free edges.
        tables=[(f,f(w)) for f in extract4]
        a=free
        while True:
            partial=0
            for f,base in tables:
                partial+=score.get(base|f(a),C)
                if 2*partial>LIMIT:break
            if 2*partial<=LIMIT:
                word=w|a
                actual=[old.read(word,ep) in price for ep in facets]
                if sum(actual)==5 and sum(a and b for a,b in zip(actual[::2],actual[1::2]))==pairs:
                    raise ValueError(('low-price candidate',word,2*partial))
            if not a:break
            a=(a-1)&free
    for root in sorted(roots):
        floor=price[root]
        if 5*floor>total_budget: continue
        lists=[]
        for j in range(10):
            rows=[(w,em[j](w)) for w in bycut[8][pick[j](root)] if floor<=low_on[w]<=total_budget-4*floor]
            lists.append(rows)
        for sub in combinations(range(11),4):
            # indices 0..9 are lateral, and 10 denotes the opposite of the anchor.
            pairs=int(10 in sub)+sum(2*i in sub and 2*i+1 in sub for i in range(5))
            if pairs>1:continue
            side=sorted([j for j in sub if j<10],key=lambda j:len(lists[j]))
            need_top=10 in sub
            out=[]
            def search(i,w,mask,total):
                if total+(4-i)*floor>total_budget:return
                if i==len(side):
                    if not need_top:terminal(w,mask,pairs);return
                    # One already assigned side fixes this trace of the opposite.
                    j=side[0];source=out[0]
                    for candidate in bycut[j][pick[9](source)]:
                        if low_on[candidate]<floor or total+low_on[candidate]>total_budget:continue
                        v=em[11](candidate)
                        if not (w^v)&mask&fm[11]:terminal(w|v,mask|fm[11],pairs)
                    return
                j=side[i]
                for candidate,v in lists[j]:
                    if total+low_on[candidate]+(3-i)*floor<=total_budget and not (w^v)&mask&fm[j]:
                        out.append(candidate);search(i+1,w|v,mask|fm[j],total+low_on[candidate]);out.pop()
            search(0,em[10](root),fm[10],floor)
    claim=json.loads((J/'phase55/window/catalogue.json').read_bytes())['checked']
    for fee,w,orbit,edges,paircount in claim['classes']:
        facets_low=[old.read(w,e) in price for e in facets]
        assert paircount==sum(a and b for a,b in zip(facets_low[::2],facets_low[1::2]))
        assert fee==2*sum(score.get(f(w),C) for f in extract4)<=LIMIT and w.bit_count()==edges
    return dict(cheap_five_labels=len(low_on),root_count=sum(5*price[r]<=total_budget for r in roots),
                joined=dict(counts),independent_min_partial={str(p):v for p,v in smallest.items()},
                priced_catalogue_rows=len(claim['classes']))
if __name__=='__main__':
    st=time.process_time();out=inspect();cost=dict(cpu_s=round(time.process_time()-st,3),peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    path=HERE/'window-audit.json'
    if '--record' in sys.argv:path.write_text(json.dumps(dict(checked=out,cost=cost),indent=1)+'\n')
    else:assert out==json.loads(path.read_bytes())['checked']
    print(out,cost)
