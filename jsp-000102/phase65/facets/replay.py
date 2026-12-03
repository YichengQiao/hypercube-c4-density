"""Independent physical intersections of all pairs of regular 302-facet charts."""
import json, hashlib, subprocess, tempfile, time, sys, resource
from collections import Counter
from pathlib import Path
from charges import ROOT,SOURCE

def run():
    start=time.monotonic();base=time.process_time()
    graphwords=json.loads(SOURCE.read_bytes())['classes']
    faces=[]
    for g in graphwords:
        E=[]
        for k,word in enumerate(g[:7]):
            for j,x in enumerate(n for n in range(128) if not (n>>k)&1):
                if (word>>j)&1:
                    E.append((x,x^(1<<k),k))
        assert len(E)==302
        rows=[]
        for j in range(6):
            sides=[[e for e in E if (e[0]>>j)&1==b and (e[1]>>j)&1==b] for b in range(2)]
            rows.extend((sum(k==6 for x,y,k in here),len(here),len(there)) for here,there in [sides,sides[::-1]])
        faces.extend(rows)
    assert len(faces)==240
    both=Counter();bad=[]
    for i,(s,x,y) in enumerate(faces):
        for j,(t,v,z) in enumerate(faces):
            if (s,x)!=(t,v):continue
            w=513-x-y-z
            both['same_shared_size_and_heavy']+=1
            if w<125 or w>132:continue
            both['also_legal_diagonal_size']+=1
            if w+4*(12+s)<=240:bad.append([i,j])
    assert not bad
    profile=[sum(t[0]==v for t in faces) for v in range(16,23)]
    assert min(t[0] for t in faces)==16 and max(t[0] for t in faces)==22
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'slices'
        subprocess.run(['g++','-std=c++20','-O3','-march=native',ROOT/'slices.cpp','-o',exe],check=True)
        raw=subprocess.check_output([exe,ROOT.parents[1]/'phase63/transfer/caps.txt','9'],text=True)
    rows=[list(map(int,row.split())) for row in raw.splitlines()]
    data=dict(candidates=len(faces)**2,filters=both,survivors=bad,chart_heavy_16_to_22=profile,hole_bounds=rows)
    ch=resource.getrusage(resource.RUSAGE_CHILDREN)
    cost=dict(cpu_seconds=round(time.process_time()-base+ch.ru_utime+ch.ru_stime,4),
              wall_seconds=round(time.monotonic()-start,4),max_rss_kib=max(ch.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    f=ROOT/'intersections.json'
    if '--record' in sys.argv:f.write_text(json.dumps(dict(checked=data,cost=cost),indent=1)+'\n')
    else:assert data==json.loads(f.read_bytes())['checked']
    print(data,cost)
if __name__=='__main__':run()
