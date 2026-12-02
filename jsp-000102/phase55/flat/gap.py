"""Upper-bound transverse eligible faces of a nearly flat seven-face."""
from collections import defaultdict
from pathlib import Path
import json,sys,time,tempfile,subprocess,resource
from flat import HERE,J,old
from shells import shells
from orbits import representatives
sys.path.insert(0,str(J/'phase53/price'))
sys.path.insert(0,str(J/'phase53/price-audit'))
from domains import truth
from optimize import maximize,options

def vertical_domains(data,wanted):
    source=data['5']['domains']
    keys=sorted(wanted|{int(k,16) for k in source})
    payload=[f'5 {len(keys)}'];nil=truth(0,5)
    for w in keys:
        verts=sorted({int(v,16) for v,t in source.get(hex(w),[])})
        payload.append(' '.join(map(str,(*truth(w,5),len(verts)))))
        for v in verts:payload.append(' '.join(map(str,(v,*nil))))
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'orbit';subprocess.run(['g++','-O3','-std=c++20',J/'phase53/price-audit/orbit.cpp','-o',exe],check=True)
        lines=subprocess.check_output([exe],input=('\n'.join(payload)+'\n').encode()).splitlines()
    out=defaultdict(list)
    for line in lines[1:]:
        j,v,*t=map(int,line.split());assert not any(t);out[keys[j]].append(v)
    return out

def build():
    data=json.loads((J/'phase53/price/physical.json').read_bytes());pool={}
    shells(data,4,pool)
    squares=[]
    for i in range(7):
        for j in range(i):
            for x in range(128):
                if x&(1<<i|1<<j):continue
                squares.append(sum(1<<old.eid(7,v,k) for v,k in ((x,i),(x^(1<<j),i),(x,j),(x^(1<<i),j))))
    assert len(squares)==672
    clean={d:{w for w in ws if all(w&sq!=sq for sq in squares)} for d,ws in pool.items()}
    reps={d:representatives(ws) for d,ws in clean.items()}
    reps[0]=[int(w,16) for w in data['words']]
    assert all(w&sq!=sq for w in reps[0] for sq in squares)
    cells=data['5']['cells'];charts={w:[old.read(w,c['edges']) for c in cells] for ws in reps.values() for w in ws}
    domains=vertical_domains(data,{x for row in charts.values() for x in row});details={}
    for d in sorted(reps):
        rows=[]
        for w in reps[d]:
            opt={'options':[domains[t] for t in charts[w]]}; m=maximize(options(opt,cells))
            rows.append(dict(word=hex(w),transverse=m['maximum'],forced_bad=d+84-m['maximum']))
        details[str(d)]=rows
    return dict(rooted_raw={str(k):len(v) for k,v in sorted(pool.items())},rooted_clean={str(k):len(v) for k,v in sorted(clean.items())},classes=details)
if __name__=='__main__':
    st=time.monotonic();result=build()
    ru=resource.getrusage(resource.RUSAGE_CHILDREN)
    cost=dict(cpu_s=round(time.process_time()+ru.ru_utime+ru.ru_stime,3),wall_s=round(time.monotonic()-st,3),peak_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,ru.ru_maxrss))
    p=HERE/'gap.json'
    if '--record' in sys.argv:p.write_text(json.dumps(dict(checked=result,cost=cost),indent=1)+'\n')
    else:assert result==json.loads(p.read_bytes())['checked']
    print([(d,len(rows),max(z['transverse'] for z in rows),min(z['forced_bad'] for z in rows)) for d,rows in result['classes'].items()],cost)
