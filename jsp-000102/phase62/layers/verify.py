"""Read edge lists and dual numbers only. Check every five-open-axis board with integer arithmetic."""
from collections import Counter,deque
from itertools import combinations
import gzip,hashlib,json,sys,time
from pathlib import Path
P=Path(__file__).resolve().parent
edges=[(x,y) for x in range(256) for y in range(x+1,256) if (x^y).bit_count()==1]
ids={e:k for k,e in enumerate(edges)}
ax=[(x^y).bit_length()-1 for x,y in edges]
# Catalogue indexing is (lower vertex, first axis, second axis), in ascending order.
faces=[]
for x in range(256):
    for i,j in combinations(range(8),2):
        b,c=1<<i,1<<j
        if not x&(b|c):
            q=sorted((ids[x,x+b],ids[x,x+c],ids[x+b,x+b+c],ids[x+c,x+b+c]))
            faces.append((i,j,q))
assert len(edges)==1024 and len({tuple(q) for i,j,q in faces})==1792

def bfs_matching(pairs):
    graph={}; left={}; right={}
    for a,b in pairs:
        if edges[a][0].bit_count()&1:a,b=b,a
        graph.setdefault(a,set()).add(b)
    for root in sorted(graph):
        if root in left:continue
        pred={};Q=deque([root]);found=None
        while Q and found is None:
            a=Q.popleft()
            for b in sorted(graph[a]):
                if b in pred:continue
                pred[b]=a
                if b not in right:
                    found=b
                    break
                Q.append(right[b])
        while found is not None:
            a=pred[found];old=left.get(a);left[a]=found;right[found]=a;found=old
    assert len(set(left.values()))==len(left) and all((min(a,b),max(a,b)) in pairs for a,b in left.items())
    return len(left)

def main(record):
    start=time.process_time()
    archive=json.loads(gzip.decompress((P/'prices.json.gz').read_bytes()))
    den=archive['den'];assert den==2**20
    ans={}
    for name,data in archive['proofs'].items():
        stream=(P/(name+'.edges')).read_bytes()
        es=[tuple(map(int,line.split())) for line in stream.splitlines()]
        assert len(es)==len(set(es))==683
        G={ids[t] for t in es};sizes=[sum(ax[e]==i for e in G) for i in range(8)]
        assert sorted(sizes)==[85]*7+[88]
        h=sizes.index(88)
        counts=Counter(len(G.intersection(q)) for i,j,q in faces)
        # A second count of cycles, by unordered pairs of common neighbours.
        nbr=[set() for i in range(256)]
        for x,y in es:nbr[x].add(y);nbr[y].add(x)
        assert sum(len(nbr[a]&nbr[b])==2 for a,b in combinations(range(256),2))==2*counts[4]
        prices={}
        for mask,reported,items in data['proofs']:
            weight=dict(items)
            assert len(weight)==len(items) and all(0<=k<1800 and w>0 for k,w in items)
            c=[weight.get(1792+j,0) for j in range(8)]
            sums=[c[j] for j in ax]
            B=0
            for k,(i,j,q) in enumerate(faces):
                value=weight.get(k,0)
                B+=3*value
                for e in q:sums[e]+=value
            B+=sum((max(0,den-u) if mask&(1<<ax[e]) else (den-u)*int(e in G)) for e,u in enumerate(sums))
            assert B+sum(t*v for t,v in zip(c,sizes))==reported and reported<683*den
            prices[mask]=(B,c,max(weight.get(k,0) for k in range(1792)))
        rows=[]
        for free in combinations(range(8),5):
            mask=sum(1<<i for i in free)
            hit=0;L={i:set() for i in free}
            for i,j,q in faces:
                opent=[k for k in (i,j) if k in free]
                if not opent:hit+=all(e in G for e in q)
                if len(opent)==1:
                    (d,)=opent
                    if all(e in G for e in q if ax[e]!=d):
                        L[d].add(tuple(sorted(e for e in q if ax[e]==d)))
            ms={i:bfs_matching(L[i]) for i in free}
            heavies=free if h in free else (h,)
            upper_bounds={}
            for heavy in heavies:
                quota=[85+3*(i==heavy) for i in range(8)]
                lower=hit+sum(max(0,ms[i]-(128-quota[i])) for i in free)
                if mask in prices:
                    B,c,top=prices[mask]
                    gap=683*den-B-sum(t*v for t,v in zip(quota,c))
                    if gap>0:
                        assert top>0
                        lower=max(lower,(gap+top-1)//top)
                upper_bounds[heavy]=lower
            assert upper_bounds[h]>0
            rows.append([mask,upper_bounds])
        all_heavy=sum(min(l.values())>0 for s,l in rows)
        labelled=[l[h] for s,l in rows]
        ans[name]=dict(input_sha256=hashlib.sha256(stream).hexdigest(),hist=[counts[i] for i in range(5)],
                       all_five=len(rows),same_heavy_excluded=sum(v>0 for v in labelled),
                       all_heavy_excluded=all_heavy,min_for_same_heavy=min(labelled),
                       exact_min_achieved_on_original=(min(labelled)==counts[4]),rows=rows)
    ans=json.loads(json.dumps(ans))
    cost=round(time.process_time()-start,3)
    dest=P/'verified.json'
    if record:dest.write_text(json.dumps(dict(checked=ans,cpu=cost),separators=(',',':'))+'\n')
    else:assert json.loads(dest.read_bytes())['checked']==ans
    print([(k,v['same_heavy_excluded'],v['all_heavy_excluded'],v['min_for_same_heavy']) for k,v in ans.items()],cost)
if __name__=='__main__':main('--record' in sys.argv)
