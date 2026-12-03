"""Look for the three previously open spectra by small horizontal changes of the 300-edge witness."""
import argparse,collections,gzip,itertools,json,time
from pathlib import Path
from scan import D,J,sha
def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');args=p.parse_args()
    src=J/'phase68/next12/h12-300.edges';start=time.process_time()
    word={(x,y) for x,y in (map(int,r.split()) for r in src.read_text().splitlines())}
    squares=[]
    for d,j in itertools.combinations(range(7),2):
        a,b=1<<d,1<<j
        for x in range(128):
            if not x&(a|b):squares.append(frozenset(((x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b))))
    assert len(squares)==672 and len(word)==300 and not any(f<=word for f in squares)
    targets={(40,40,41,41,42,43),(40,40,41,42,42,42),(40,41,41,41,42,42)}
    result={};all_edges=set().union(*squares)
    by=collections.defaultdict(list)
    def axis(e):return (e[0]^e[1]).bit_length()-1
    for e in word:by[axis(e)].append(e)
    def tryit(g,add,delete):
        c=collections.Counter(axis(e) for e in g)
        spec=tuple(sorted(c[i] for i in range(6)))
        if spec not in targets or spec in result:return
        assert c[6]==52 and len(g)==299 and not any(f<=g for f in squares)
        result[spec]=dict(axes=[c[i] for i in range(7)],added=[list(e) for e in add],removed=[list(e) for e in delete],edges=[list(e) for e in sorted(g)])
    for i in range(6):
        tryit(word-{min(by[i])},[],[min(by[i])])
    counts=[len(by[i]) for i in range(6)]
    for e in sorted(all_edges-word):
        a=axis(e)
        if a==6:continue
        blockers=[f-{e} for f in squares if e in f and f-{e}<=word]
        if len(blockers)>2:continue  # blockers at one missing edge have disjoint residual edges
        for i,j in itertools.combinations_with_replacement(range(6),2):
            d=counts.copy();d[a]+=1;d[i]-=1;d[j]-=1;spec=tuple(sorted(d))
            if spec not in targets or spec in result:continue
            for x,y in itertools.product(sorted(by[i]),sorted(by[j])):
                if x!=y and all(x in f or y in f for f in blockers):
                    tryit((word|{e})-{x,y},[e],[x,y]);break
    # Start from the other independently verified 299-edge witnesses as well.
    slots=sorted(all_edges);index={e:j for j,e in enumerate(slots)}
    facewords=[sum(1<<index[e] for e in f) for f in squares]
    byaxis=[sum(1<<j for j,e in enumerate(slots) if axis(e)==i) for i in range(7)]
    seeds=[];sources={}
    for inp in sorted(D.glob('term-*.json.gz')):
        srcdata=json.loads(gzip.decompress(inp.read_bytes()))['checked']
        for item in srcdata['cases']:
            if item['answer'] is True:
                sources[inp.name]=sha(inp.read_bytes());seeds.append(sum(1<<index[tuple(e)] for e in item['evidence']))
    seeds.extend(sum(1<<index[tuple(e)] for e in r['edges']) for r in result.values())
    seen=set(seeds);queue=collections.deque(seeds);visits=0
    while queue and visits<500 and len(result)<len(targets):
        g=queue.popleft();visits+=1
        groups=collections.defaultdict(list)
        for f in facewords:
            m=f&~g
            if m.bit_count()==1:groups[m].append(f&m.__invert__())
        cand=((1<<448)-1)^g
        while cand:
            e=cand&-cand;cand-=e;block=groups.get(e,[])
            if len(block)>1:continue
            moves=block[0] if block else g
            while moves:
                a=moves&-moves;moves-=a
                if bool(e&byaxis[6])!=bool(a&byaxis[6]):continue
                ng=g^a^e
                if ng in seen:continue
                seen.add(ng);queue.append(ng)
                c=[(ng&w).bit_count() for w in byaxis];spec=tuple(sorted(c[:6]))
                if spec not in targets or spec in result:continue
                assert c[6]==52 and ng.bit_count()==299 and all(f&~ng for f in facewords)
                result[spec]=dict(axes=c,edges=[list(p) for i,p in enumerate(slots) if ng>>i&1])
    data=dict(seed_sha=sha(src.read_bytes()),terminal_seed_sha=sources,visited=visits,found=[list(v) for v in sorted(result)],witnesses=[result[v] for v in sorted(result)])
    out=D/'controls.json.gz'
    if args.record:out.write_bytes(gzip.compress(json.dumps(dict(checked=data,cpu_s=round(time.process_time()-start,4)),separators=(',',':')).encode(),mtime=0))
    else:assert json.loads(gzip.decompress(out.read_bytes()))['checked']==data
    print(data['found'],round(time.process_time()-start,4))
if __name__=='__main__':main()
