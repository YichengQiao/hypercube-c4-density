"""Rebuild actual seven-cube graphs from matched pairs of six-cube layers."""
from collections import Counter
from itertools import combinations
from hashlib import sha256
from pathlib import Path
import argparse, gzip, json, time
D=Path(__file__).resolve().parent
OLD=D.parents[1]/'phase64/census'

def unpack(row):
    return {(x,x^(1<<i)) for i,w in enumerate(row[:6]) for x in range(64)
            if x&(1<<i)==0 and w>>(x%(1<<i)+(x>>(i+1))*(1<<i))&1}
def transform(edges,tr,perm):
    vertex=[tr^sum(1<<p for i,p in enumerate(perm) if x>>i&1) for x in range(64)]
    return {tuple(sorted((vertex[x],vertex[y]))) for x,y in edges}
def independent(edges):
    left=[x for x in range(64) if x.bit_count()%2==0]
    adj={x:[] for x in left}
    for x,y in sorted(edges):
        if x not in adj:x,y=y,x
        adj[x].append(y)
    mate={}
    def path(x,seen):
        for y in adj[x]:
            if y in seen:continue
            seen.add(y)
            if y not in mate or path(mate[y],seen):
                mate[y]=x
                return True
        return False
    for x in left:path(x,set())
    l=set(left)-set(mate.values());r=set();stack=list(l)
    while stack:
        x=stack.pop()
        for y in adj[x]:
            if mate.get(y)==x or y in r:continue
            assert y in mate
            r.add(y)
            if mate[y] not in l:l.add(mate[y]);stack.append(mate[y])
    cover=(set(left)-l)|r
    assert len(mate)==len(cover) and len(set(mate.values()))==len(mate)
    assert all(tuple(sorted((x,y))) in edges for y,x in mate.items())
    assert all(x in cover or y in cover for x,y in edges)
    return len(mate),sorted(set(range(64))-cover)
def audit(a,b,name,data):
    m,good=independent(a&b)
    assert len(good)>=35
    keep=good[:35]
    edges=a|{(x+64,y+64) for x,y in b}|{(x,x+64) for x in keep}
    assert len(edges)==len(a)+len(b)+35 and all(0<=x<y<128 and (x^y).bit_count()==1 for x,y in edges)
    hist=[0]*5
    for i,j in combinations(range(7),2):
        for x in range(128):
            si,sj=1<<i,1<<j
            if x&(si|sj):continue
            hist[sum(e in edges for e in ((x,x+si),(x,x+sj),(x+si,x+si+sj),(x+sj,x+si+sj)))]+=1
    assert sum(hist)==672 and hist[-1]==0
    return dict(origin=name,parameters=data,bottom=len(a),top=len(b),matching=m,vertical=keep,squares=hist,edges=sorted(edges))
def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');args=p.parse_args()
    t=time.process_time()
    src={n:OLD/f'atlas{n}.json.gz' for n in (131,132)}
    rep={n:json.loads(gzip.decompress(s.read_bytes()))['graphs'] for n,s in src.items()}
    tops=(0,39,94);btm={131:(0,249,5794,12001),132:(0,24,71,121)}
    maps=[list(range(6)),[1,0,2,3,4,5]]
    hists={};samples=[]
    for n in (131,132):
        h=Counter()
        for i in btm[n]:
            a=unpack(rep[n][i]);assert len(a)==n
            for j in tops:
                for pi,perm in enumerate(maps):
                    for tr in (0,3,13,20,37,42,54,63):
                        b=transform(unpack(rep[132][j]),tr,perm)
                        assert len(b)==132
                        m,_=independent(a&b);h[m]+=1
                        if m<=29 and not any(z['bottom']==n for z in samples):
                            samples.append(audit(a,b,'atlas sample',[i,j,pi,tr]))
        hists[n]=dict(sorted(h.items()))
    fid=OLD/'facet302.json';row=json.loads(fid.read_bytes())['rooted_boards'][0]
    a=unpack([u%2**32 for u in row[:6]]);b=unpack([u>>32 for u in row[:6]])
    assert len(a)==len(b)==132 and row[6].bit_count()==38
    for n in (131,132):
        cut=a-{min(a)} if n==131 else a
        samples.append(audit(cut,b,'old physical 302-edge facet, rooted board 0',dict(removed_bottom_edge=min(a) if n==131 else None)))
    data=dict(input_sha256={s.name:sha256(s.read_bytes()).hexdigest() for s in [*src.values(),fid]},
              bottom_indices=btm,top_indices=tops,translations=[0,3,13,20,37,42,54,63],permutations=maps,
              matching_distribution=hists,graphs=samples)
    data=json.loads(json.dumps(data))
    out=D/'checked.json'
    if args.record:out.write_text(json.dumps(dict(checked=data,cpu_seconds=round(time.process_time()-t,4)),separators=(',',':'))+'\n')
    else:assert json.loads(out.read_bytes())['checked']==data
    print(hists,[(s['bottom'],s['matching'],s['squares']) for s in samples],round(time.process_time()-t,4))
if __name__=='__main__':main()

