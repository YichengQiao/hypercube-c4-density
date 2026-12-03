"""Independently compare a fixed spread of near inputs on every other quota split."""
from pathlib import Path
import argparse,tempfile,json,subprocess,hashlib,resource,time,os
D=Path(__file__).resolve().parent
def go(o):
    now=time.monotonic()
    w=o.dir
    lines=(w/'2').read_bytes().splitlines(keepends=True)
    assert len(lines)==16205
    ids=[j*16203//63 for j in range(64)]
    inp=lines[0]+b''.join(lines[i+1]for i in ids)
    rows=[]
    with tempfile.TemporaryDirectory() as t:
        t=Path(t)
        for n in ('132','130b','s2'):(t/n).symlink_to((w/n).resolve())
        (t/'2').write_bytes(inp)
        for lo,hi in [(58,66),(89,105)]:
            a=subprocess.run([o.a.resolve(),str(lo),str(hi),'s2',o.x.resolve(),'16'],input=inp,cwd=t,capture_output=True,check=True)
            (t/'ref').write_bytes(a.stdout)
            b=subprocess.run([o.b.resolve(),o.y.resolve(),'2','ref',str(lo),str(hi),'32'],cwd=t,capture_output=True,check=True)
            v=[[int(n)for n in r.split()]for r in a.stdout.splitlines()]
            u=[[int(n)for n in r.split()]for r in b.stdout.splitlines()]
            assert len(v)==len(u)==hi-lo
            for i,(s,q) in enumerate(zip(v,u)):
                assert s[0]==lo+i and s[1]==64
                assert all(s[k]==q[k]for k in range(16)if k not in [5,8,11])
                assert q[16]==0
                rows.append([s[0],*s[-4:],q[17]])
    s=dict(selected=ids,subset_sha=hashlib.sha256(inp).hexdigest(),rows=rows)
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    info=dict(checked=s,child_cpu=r.ru_utime+r.ru_stime,peak_kib=r.ru_maxrss,wall=time.monotonic()-now)
    f=D/'sample.json'
    if o.record:f.write_text(json.dumps(info,indent=1)+'\n')
    assert json.loads(f.read_bytes())['checked']==s
    print('64 x',len(rows),sum(x[4] for x in rows),info['child_cpu'])
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    for n in ('dir','a','x','b','y'):ap.add_argument(n,type=Path)
    ap.add_argument('--record',action='store_true')
    go(ap.parse_args())
