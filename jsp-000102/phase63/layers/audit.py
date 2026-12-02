"""Physical graph audit, including every signed heavy-axis closure and all two-sided Q6 star tests."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json,sys,time
P=Path(__file__).resolve().parent
def read(name,expected=683):
    rows=[tuple(map(int,l.split())) for l in (P/(name+'.edges')).read_bytes().splitlines()]
    G=set(rows);assert len(rows)==len(G) and (expected is None or len(G)==expected) and all(0<=x<y<256 and (x^y).bit_count()==1 for x,y in G)
    return G
def test(G,profile=True):
    adj=[0]*256;cols=[set() for i in range(8)]
    for x,y in G:
        k=(x^y).bit_length()-1;adj[x]|=1<<k;adj[y]|=1<<k;cols[k].add(x)
    weight=list(map(len,cols))
    if profile:assert sorted(weight)==[85]*7+[88]
    ans={};cap={2:3,3:9,4:24,5:56,6:132,7:304};star=[]
    for d,lim in cap.items():
        h=Counter()
        for ds in combinations(range(8),8-d):
            mask=sum(1<<k for k in ds)
            c=Counter(x&mask for x,y in G if not (x^y)&mask)
            keys=[x for x in range(256) if not x&~mask]
            h.update(c[k] for k in keys)
            if d==6:
                tbl=Counter()
                for x,v in enumerate(adj):
                    deg=(v&~mask).bit_count()
                    val=4*(deg*(deg-1)*(deg-2)//6)+2*(deg==6)-5*(deg<=2)
                    tbl[x&mask,x.bit_count()%2]+=val
                star.extend(tbl[a,b] for a in keys for b in (0,1))
        ans[d]=dict(min=min(h),max=max(h),bad=sum(v for k,v in h.items() if k>lim),faces=sum(h.values()))
        if d==2:hist=[h[i] for i in range(5)]
    # Four-cycles counted again from pairs of vertices sharing two chosen neighbours.
    nb=[{x^(1<<i) for i in range(8) if v>>i&1} for x,v in enumerate(adj)]
    assert sum(len(nb[x]&nb[y])==2 for x,y in combinations(range(256),2))==2*hist[4]
    heavy=weight.index(max(weight));directions=[i for i in range(8) if i!=heavy]
    holes={sum(((v>>i)&1)<<k for k,i in enumerate(directions)) for v in range(256)
           if not(v>>heavy&1) and v not in cols[heavy]}
    if profile:assert len(holes)==40
    excess=[]
    for sign in range(128):
        down=set()
        for x in holes:
            v=x^sign;y=v
            while True:
                down.add(y)
                if not y:break
                y=(y-1)&v
        excess.append(len(down)-len(holes))
    full={v for v in range(256) if adj[v]==255}
    full_full=sum(x in full and y in full for x,y in G)
    unate=[]
    for i in range(8):
        if not any({(0,1),(1,0)}<={(v in cols[i],(v|(1<<j)) in cols[i]) for v in range(256) if not(v&((1<<i)|(1<<j)))}
                   for j in range(8) if i!=j):unate.append(i)
    return dict(edges=len(G),hist=hist,D=sum(hist[::2]),Z=hist[0],full_squares=hist[4],directions=weight,proper_faces=ans,
                full_vertices=sorted(full),full_full=full_full,minimum_closure_excess=min(excess),unate=unate,
                local_Q6_stars=dict(tested=len(star),max=max(star),failed=sum(v>632 for v in star)))
def main(record):
    tick=time.process_time();out={}
    for name in ['one','eleven','twentytwo','cap18','steep-star','growth-best','glued-298-300','glued-299-299']:
        if (P/(name+'.edges')).is_file():
            G=read(name,None);out[name]=test(G,len(G)==683)
            if name.startswith('glued'):
                assert out[name]['full_squares']==0 and sorted(out[name]['directions'][:7])==[85]*6+[88]
            if name=='steep-star':
                source=read('eleven')
                out[name]['edits_from_eleven_by_axis']=[sum(x^y==1<<k for x,y in G^source) for k in range(8)]
    out=json.loads(json.dumps(out));dest=P/'audit.json'
    if record:dest.write_text(json.dumps(dict(checked=out,cpu=round(time.process_time()-tick,3)),indent=1)+'\n')
    else:assert json.loads(dest.read_bytes())['checked']==out
    for n,r in out.items():print(n,r['hist'],r['local_Q6_stars'],r['minimum_closure_excess'],r['unate'])
if __name__=='__main__':main('--record' in sys.argv)
