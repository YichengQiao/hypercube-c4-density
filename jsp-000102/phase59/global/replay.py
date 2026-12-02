"""Rebuild the two finite audits under Linux/WSL and check physical incidence."""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import argparse,hashlib,json,resource,subprocess,tempfile,time

HERE=Path(__file__).resolve().parent

def physical():
    path=HERE.parents[1]/'phase57/layers/one-square.edges'
    edges={tuple(map(int,line.split())) for line in path.read_text().splitlines()}
    assert all(0<=x<y<256 and (x^y).bit_count()==1 for x,y in edges)
    p=Counter((x^y).bit_length()-1 for x,y in edges)
    assert sorted(p.values())==[85]*7+[88] and len(edges)==683
    heavy=next(i for i in p if p[i]==88); light=sorted(set(p)-{heavy})
    def val(v,d):return (v>>d)&1
    cells={}
    for i,j in combinations(light,2):
        sizes={}
        for a,b in product(range(2),repeat=2):
            # Identify the physical 64 vertices first and count its internal edges.
            vertices={v for v in range(256) if (val(v,i),val(v,j))==(a,b)}
            n=sum(x in vertices and y in vertices for x,y in edges)
            sizes[a,b]=n
            cells[i,j,a,b]=n>=129
        assert sum(sizes.values())==513 and max(sizes.values())>=129
    hist=Counter();present=Counter();full=0
    for v in range(256):
        for i,j in combinations(range(8),2):
            if val(v,i) or val(v,j):continue
            u,w=v^(1<<i),v^(1<<j);z=u^(1<<j)
            full+=all(tuple(sorted(edge)) in edges for edge in ((v,u),(v,w),(u,z),(w,z)))
        if val(v,heavy):continue
        hits=sum(cells[i,j,val(v,i),val(v,j)] for i,j in combinations(light,2))
        hist[hits]+=1
        if (v,v^(1<<heavy)) in edges:present[hits]+=1
    assert full==1 and max(hist)>=7
    return dict(physical_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),heavy_axis=heavy,
                total_6faces_129=sum(cells.values()),active_position_histogram=sorted(hist.items()),
                selected_position_histogram=sorted(present.items()),occupied_edges=len(edges),full_squares=full)

def usage():
    return sum((r.ru_utime+r.ru_stime) for r in (resource.getrusage(w) for w in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--record',action='store_true');args=parser.parse_args()
    start=time.perf_counter();cpu=usage();ctrl=physical()
    with tempfile.TemporaryDirectory(prefix='q8-dense-six-') as tmp:
        exe=Path(tmp)/'audit'
        subprocess.run(['g++','-std=c++20','-O2',str(HERE/'check.cpp'),'-o',str(exe)],check=True)
        finite=json.loads(subprocess.check_output([str(exe)]))
    data=dict(checks={'physical':ctrl,'abstract':finite},cpu_seconds=round(usage()-cpu,4),
              wall_seconds=round(time.perf_counter()-start,4))
    out=HERE/'receipt.json'
    if args.record:out.write_text(json.dumps(data,indent=2)+'\n')
    else:assert json.loads(out.read_bytes())['checks']==json.loads(json.dumps(data['checks']))
    print(json.dumps(data))
if __name__=='__main__':main()
