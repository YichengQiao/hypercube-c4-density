"""Recheck the weak near-flat rows using agreement of top edges as well as verticals."""
from pathlib import Path
from collections import defaultdict
import json,sys,time,tempfile,resource,subprocess
from flat import HERE,J,old
sys.path.insert(0,str(J/'phase53/price'))
sys.path.insert(0,str(J/'phase53/price-audit'))
from domains import truth,pack
from optimize import maximize

def domains(source,keys):
    keys=sorted(keys|{int(x,16) for x in source});payload=[f'5 {len(keys)}']
    for w in keys:
        ds=source.get(hex(w),[]);payload.append(' '.join(map(str,(*truth(w,5),len(ds)))))
        for a,b in ds:payload.append(' '.join(map(str,(int(a,16),*truth(int(b,16),5)))))
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'orbit';subprocess.run(['g++','-O3','-std=c++20',J/'phase53/price-audit/orbit.cpp','-o',exe],check=True)
        lines=subprocess.check_output([exe],input=('\n'.join(payload)+'\n').encode()).splitlines()
    out=defaultdict(list)
    for line in lines[1:]:
        j,v,*t=map(int,line.split());out[keys[j]].append((v,pack(tuple(t),5)))
    return out

def run():
    data=json.loads((J/'phase53/price/physical.json').read_bytes())
    source=json.loads((HERE/'gap.json').read_bytes())['checked']['classes']
    work=[(d,int(row['word'],16)) for k,rs in source.items() for d in [int(k)] for row in rs if d>0 and 2*d+84-row['transverse']<48]
    cells=data['5']['cells'];keys={w:[old.read(w,c['edges']) for c in cells] for _,w in work}
    dom=domains(data['5']['domains'],{v for kk in keys.values() for v in kk})
    answers={}
    for d,w in work:
        rows=[]
        for j,(c,h) in enumerate(zip(cells,keys[w])):
            v=c['vertices'];e=c['edges'];mask=sum(1<<x for x in v)|(sum(1<<x for x in e)<<128)
            for a,b in dom[h]:rows.append((j,mask,old.lift(a,v)|(old.lift(b,e)<<128)))
        z=maximize(rows)
        answers[hex(w)]={'d':d,'joint_rows':z['option_count'],'agreement_upper':z['maximum']}
    floors={}
    for k,rs in source.items():
        if k=='0':continue
        d=int(k);floors[k]=min(2*d+84-answers.get(row['word'],{'agreement_upper':row['transverse']})['agreement_upper'] for row in rs)
    return dict(weak=answers,lower_by_minimum_defects=floors)
if __name__=='__main__':
    st=time.monotonic();out=run();ru=resource.getrusage(resource.RUSAGE_CHILDREN)
    cost=dict(cpu_s=round(time.process_time()+ru.ru_utime+ru.ru_stime,3),wall_s=round(time.monotonic()-st,3),peak_kib=max(ru.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    p=HERE/'mixed.json'
    if '--record' in sys.argv:p.write_text(json.dumps(dict(checked=out,cost=cost),indent=1)+'\n')
    else:assert out==json.loads(p.read_bytes())['checked']
    print(len(out['weak']),out['lower_by_minimum_defects'],cost)
