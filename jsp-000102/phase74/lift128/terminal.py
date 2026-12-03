"""Use the alternative 132+132 far comparison on the grouped mandatory cores."""
from generate import *
import far
def main(o):
    t=cpu();w=time.monotonic()
    o.work.mkdir(exist_ok=True)
    far.build(o.work,not o.ptx,o.include,False)
    assert stamp(o.input)==read(P/'fit.json')['checked']['cores']
    with o.input.open('rb')as f:
        r=subprocess.run([o.work/'scan',o.work/'bank','112',o.ptx or 'cpu'],stdin=f,capture_output=True,timeout=o.timeout,check=True)
    vs=[list(map(int,s.split()))for s in r.stdout.splitlines()]
    assert len(vs)==168829 and all(v[0]==i for i,v in enumerate(vs))
    ck=dict(rows=len(vs),sums=list(map(sum,zip(*vs)))[1:],miss=[v[0]for v in vs if v[-1]],sha=sha(r.stdout))
    d=dict(checked=ck,clock=r.stderr.decode().strip(),cpu_s=cpu()-t,wall_s=time.monotonic()-w,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,ptx=stamp(o.ptx)if o.ptx else None)
    f=P/'terminal.json'
    if o.record:f.write_text(json.dumps(d,indent=1)+'\n')
    assert read(f)['checked']==ck
    print(d)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('input',type=Path);p.add_argument('work',type=Path)
    p.add_argument('--ptx',type=Path)
    p.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    p.add_argument('--timeout',type=int,default=3600)
    p.add_argument('--record',action='store_true')
    main(p.parse_args())
