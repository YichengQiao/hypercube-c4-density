from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from collections import defaultdict
import resource, subprocess, tempfile, time, sys, json
P=Path(__file__).resolve().parent
J=P.parents[1]

def edgeid(n,x,i):
    omitted=(x&((1<<i)-1)) | ((x>>(i+1))<<i)
    return i*(1<<(n-1))+omitted

def edge_order(d):
    return [(x,i) for i in range(d) for x in range(1<<d) if not (x>>i&1)]

@lru_cache(None)
def truth(w,d):
    return tuple(sum(((w>>edgeid(d,x,i))&1)<<x for x in range(1<<d)) for i in range(d))

@lru_cache(None)
def pack(t,d):
    return sum(((t[i]>>x)&1)<<edgeid(d,x,i) for x,i in edge_order(d))

def readbits(w,positions):
    return sum(((w>>i)&1)<<k for k,i in enumerate(positions))

def audit(exe,d,ref,roots):
    raw=defaultdict(set)
    cells=[]; charts=[[] for _ in roots]
    for normal in combinations(range(7),7-d):
        free=[i for i in range(7) if i not in normal]
        disp=[sum((x>>i&1)<<a for i,a in enumerate(free)) for x in range(1<<d)]
        for values in product((0,1),repeat=len(normal)):
            origin=sum(v<<i for i,v in zip(normal,values))
            pts=[origin^v for v in disp]
            edges=[edgeid(7,pts[x],free[i]) for x,i in edge_order(d)]
            cells.append(dict(vertices=pts,edges=edges))
            for r,w in enumerate(roots):
                key=readbits(w,edges); charts[r].append(hex(key))
                for j in normal:
                    vert=readbits(w,[edgeid(7,x,j) for x in pts])
                    opposite=[edgeid(7,pts[x]^(1<<j),free[i]) for x,i in edge_order(d)]
                    raw[key].add((vert,readbits(w,opposite)))
    assert charts==ref['charts'] and cells==ref['cells']
    keys=sorted(raw); payload=[f'{d} {len(keys)}']
    for w in keys:
        payload.append(' '.join(map(str,(*truth(w,d),len(raw[w])))))
        for v,t in sorted(raw[w]):
            payload.append(' '.join(map(str,(v,*truth(t,d)))))
    lines=subprocess.check_output([str(exe)],input=('\n'.join(payload)+'\n').encode()).splitlines()
    out=defaultdict(set)
    for line in lines[1:]:
        i,v,*t=map(int,line.split())
        packed=pack(tuple(t),d)
        assert truth(packed,d)==tuple(t)
        out[keys[i]].add((v,packed))
    exp={int(k,16):{(int(v,16),int(t,16)) for v,t in a} for k,a in ref['domains'].items()}
    assert set(keys)==set(exp) and out==exp
    return dict(base_dimension=d,faces_per_root=len(cells),bottom_patterns=len(keys),
                image_hits=int(lines[0]),raw_extensions=sum(map(len,raw.values())),
                completed_extensions=sum(map(len,out.values())))

def main():
    t=time.monotonic()
    roots=[int(w,16) for w,_ in json.loads((J/'phase46/high/overlap.json').read_bytes())['checked']['patterns']]
    ref=json.loads((P.parent/'price/physical.json').read_bytes())
    assert roots==[int(w,16) for w in ref['words']]
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'orb'
        subprocess.run(['g++','-O3','-std=c++20',str(P/'orbit.cpp'),'-o',str(exe)],check=True)
        result=[audit(exe,d,ref[str(d)],roots) for d in [5,6]]
    path=P/'domains.json'
    if '--save' in sys.argv: path.write_text(json.dumps(result,indent=2)+'\n')
    else: assert result==json.loads(path.read_bytes())
    ru=resource.getrusage(resource.RUSAGE_CHILDREN)
    print(result,dict(cpu=time.process_time()+ru.ru_utime+ru.ru_stime,wall=time.monotonic()-t,peak_kib=max(ru.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)))

if __name__=='__main__': main()
