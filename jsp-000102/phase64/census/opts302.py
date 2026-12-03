"""Extract every saturated conditional three-axis partition and its exact required direction tuple."""
import gzip,json,subprocess,tempfile,time,resource
from functools import lru_cache
from pathlib import Path
from itertools import permutations,combinations
from conditions import D, charts, forms
def boards(locations=False):
    gs=json.loads((D/'facet302.json').read_bytes())['classes']
    values={k:xs for k,*xs in json.loads(gzip.decompress((D/'conditional-prices.json.gz').read_bytes()))}
    triples=list(combinations(range(6),3))
    @lru_cache(maxsize=400000)
    def extract(h,c):
        r=0;b=1
        while c:
            low=c&-c;r+=b*bool(h&low);b*=2;c-=low
        return r
    maps=[]
    for g in gs:
        maps.append([[(c,k,j) for c,k,j in cs] for _,cs in charts(g[:7])])
    for line in gzip.decompress((D/'filter302-open.txt.gz').read_bytes()).splitlines():
        i,h,slack=line.split();i=int(i);h=int(h,16);assert int(slack)==0
        tight=[]
        for l,(tri,cs) in enumerate(zip(triples,maps[i])):
            row=[(k,forms()[j][1][extract(h,c)],j//16) for c,k,j in cs]
            goal=[*(43 if d<3 else 39 for d in tri),85]
            total=sum(values[k][m] for k,m,p in row)
            assert total>=sum(goal)
            if total==sum(goal):tight.append((l,row,goal) if locations else (row,goal))
        assert tight
        yield i,h,tight

def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');o=p.parse_args()
    st=time.monotonic();rows=list(boards());need=sorted({(w,h) for i,m,ts in rows for row,goal in ts for w,h,p in row})
    print('boards',len(rows),'tight',sum(len(ts) for i,m,ts in rows),'queries',len(need),flush=True)
    caps={k:xs for k,*xs in json.loads(gzip.decompress((D/'conditional-prices.json.gz').read_bytes()))}
    inp=''.join(f'{w} {h} {caps[w][h]}\n' for w,h in need).encode()
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'opts';subprocess.run(['g++','-std=c++20','-O3','-march=native',D/'optimal.cpp','-o',exe],check=True)
        out=subprocess.check_output([exe],input=inp)
    solutions={}
    for line in out.splitlines():
        w,h,*vec=map(int,line.split());assert vec
        solutions[w,h]=[tuple((v>>(5*k))&31 for k in range(4)) for v in vec]
    assert sorted(solutions)==need
    axes=list(permutations(range(3)))
    @lru_cache(None)
    def options(w,h,p):
        return tuple(tuple(s[a] for a in axes[p]) for s in solutions[w,h])
    @lru_cache(None)
    def reachable(key,goal):
        # The row sum is exact, so the crossing total follows from the other three.
        items=sorted((options(*s) for s in key),key=len)
        lo=[0,0,0];hi=[0,0,0];offset=[];norm=[]
        for opt in items:
            a=[min(v[j] for v in opt) for j in range(3)]
            b=[max(v[j] for v in opt) for j in range(3)]
            for j in range(3):lo[j]+=a[j];hi[j]+=b[j]
            norm.append([tuple(v[j]-a[j] for j in range(3)) for v in opt])
        if any(not lo[j]<=goal[j]<=hi[j] for j in range(3)):return False
        bound=tuple(goal[j]-lo[j] for j in range(3));seen={(0,0,0)}
        for opt in norm:
            seen={(x+a,y+b,z+c) for x,y,z in seen for a,b,c in opt if x+a<=bound[0] and y+b<=bound[1] and z+c<=bound[2]}
            if not seen:return False
        return bound in seen
    old={};surv=[]
    for i,h,ts in rows:
        if all(reachable(tuple(sorted(row)),tuple(goal[:3])) for row,goal in ts):surv.append([i,h])
        old[i]=old.get(i,0)+1
    summary=dict(tests=len(rows),queries=len(need),input=sorted(old.items()),open=[[i,sum(1 for k,h in surv if k==i)] for i in sorted(old)])
    print(summary,flush=True);ch=resource.getrusage(resource.RUSAGE_CHILDREN)
    for name,raw in [('optimal302.json',json.dumps(summary,indent=1).encode()+b'\n'),('optimal302-open.json.gz',json.dumps(surv,separators=(',',':')).encode()),('optimal302-tables.txt.gz',out)]:
        f=D/name
        if o.record:f.write_bytes(gzip.compress(raw,mtime=0) if f.suffix=='.gz' else raw)
        else:assert (gzip.decompress(f.read_bytes()) if f.suffix=='.gz' else f.read_bytes())==raw
    print('cpu',round(time.process_time()+ch.ru_utime+ch.ru_stime,3),'wall',round(time.monotonic()-st,3),'rss',max(ch.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),flush=True)
if __name__=='__main__':main()
