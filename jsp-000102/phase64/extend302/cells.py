"""Quote all labelled Q4 sections with one fixed seven-cube layer and physical common-edge conflicts."""
from pairs import *
from itertools import combinations
from collections import Counter

def cells(g):
    result=[]
    for axes in combinations(range(7),4):
        all_axes=sum(1<<d for d in axes)
        for loc in range(128):
            if loc&all_axes:continue
            points=[loc+sum(((x>>k)&1)<<d for k,d in enumerate(axes)) for x in range(16)]
            inside=[]
            for x in range(16):
                for j,d in enumerate(axes):
                    if x>>j&1:continue
                    y=x^(1<<j);even=y if x.bit_count()&1 else x
                    inside.append((8*j+(even&7),points[x],d))
            mask=sum(1<<idx for idx,x,d in inside if (x,x+(1<<d)) in g)
            result.append((axes,points,inside,mask))
    return result

def main(record):
    t0=time.monotonic();c0=time.process_time();L,_,_=sources()
    allcells=[cells(g) for g in L]
    words=sorted({w for group in allcells for ax,pts,ed,w in group})
    with tempfile.TemporaryDirectory() as td:
        binary=Path(td)/'cells';compile(D/'cells.cpp',binary)
        data=subprocess.run([binary],input=(str(len(words))+'\n'+' '.join(map(str,words))).encode(),capture_output=True,check=True)
    maxima={}
    for line in data.stdout.splitlines():
        w,canonical,value=map(int,line.split());maxima[w]=canonical,value
    universe,types=map(int,data.stderr.split())
    rows=[]
    for i,group in enumerate(allcells):
        acc=Counter()
        for ax,pts,ed,w in group:acc[ax]+=maxima[w][1]
        gaps=sorted([v-85-sum(quota[d] for d in ax),list(ax),v] for ax,v in acc.items())
        rows.append(dict(fixed=i,min_slack=gaps[0][0],best_axes=gaps[0][1],sum_bound=gaps[0][2],all=gaps))
    result=json.loads(json.dumps(dict(words=words,maxima=[maxima[w] for w in words],types=types,maximal_labels=universe,rows=rows)))
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    cost=dict(cpu_seconds=round(time.process_time()-c0+u.ru_utime+u.ru_stime,3),wall_seconds=round(time.monotonic()-t0,3),
              peak_kib=max(u.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    f=D/'cells.json'
    if record:f.write_text(json.dumps(dict(checked=result,cost=cost),separators=(',',':'))+'\n')
    else:assert result==json.loads(f.read_bytes())['checked']
    print(len(words),types,[r['min_slack'] for r in rows],cost)
if __name__=='__main__':main('--record' in sys.argv)
