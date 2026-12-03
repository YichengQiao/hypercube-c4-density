"""Replay the pointed minimum-axis projection. No SAT solver or optimizer is used."""
import json, subprocess,sys,tempfile,time,resource
from pathlib import Path
import check
D=check.D;src=check.J/'phase63/transfer/caps.txt'
def main():
    t=time.process_time();base=json.loads((D/'checked.json').read_bytes())['checked']['spectra']
    rows=[(n,v) for n in [131,132] for v in base[str(n)]['allowed']]
    inp=src.read_text().strip()+'\n'+str(len(rows))+'\n'+'\n'.join(' '.join(str(85-e) for e in a) for n,a in rows)+'\n'
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'boards'
        subprocess.run(['g++','-std=c++20','-O3','-mbmi2',str(D/'boards.cpp'),'-o',str(exe)],check=True)
        proc=subprocess.run([exe],input=inp,text=True,capture_output=True,check=True)
        lines=proc.stdout.splitlines()
    physical=[list(map(int,l.split())) for l in proc.stderr.splitlines()]
    entries=[dict(index=k,holes=str(h),degrees=d,far_sorted=rows[k][1]) for k,h,*d in physical]
    assert len(set((r['holes'],tuple(r['degrees'])) for r in entries))==len(entries)
    assert len({(r['index'],r['holes']) for r in entries})==sum(int(l.split()[3]) for l in lines[1:])
    target=D/'physical.json'
    if '--record' in sys.argv:target.write_text(json.dumps(entries,separators=(',',':'))+'\n')
    else:assert json.loads(target.read_bytes())==entries
    witness=[list(map(int,l.split())) for l in lines[1:]]
    assert len(witness)==len(rows)
    data=dict(upstream_cap_sha256=check.sha256(src.read_bytes()).hexdigest(),smaller_five_representatives=int(lines[0].split()[1]),
              cases=[dict(far_size=n+132+35,far=v,near_five=c,near_min=d,boards_started=a,
                           boards_remaining=b,witness=str(w)) for (n,v),(c,d,a,b,w) in zip(rows,witness)])
    child=resource.getrusage(resource.RUSAGE_CHILDREN);cpu=round(time.process_time()-t+child.ru_utime+child.ru_stime,3)
    print([(v['far'],v['boards_started'],v['boards_remaining']) for v in data['cases']],cpu,flush=True)
    out=D/'boards.json'
    if '--record' in sys.argv:out.write_text(json.dumps(dict(checked=data,cpu_seconds=cpu),indent=1)+'\n')
    else:assert json.loads(out.read_bytes())['checked']==data
if __name__=='__main__':main()

