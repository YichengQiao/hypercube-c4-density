from pathlib import Path
import sys,gzip,hashlib,json,subprocess as sp,resource,time,os
from collections import Counter
P=Path(__file__).resolve().parent
J=P.parents[1]
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def load(d):
    src=gzip.decompress((d/'5.gz').read_bytes())
    assert hashlib.sha256(src).hexdigest()==json.loads((J/'phase85/open17/5.json').read_bytes())['checked']['sha']
    rows=json.loads(src)['words']
    assert len(rows)==247496 and all(v==5 and len(w)==(17 if i<246924 else 19)for i,(v,w) in enumerate(rows))
    return rows[:246924]
def test(x,ids,c,w):
    assert 'CUBE48_EMIT_PLAN' not in os.environ
    env=dict(os.environ,TWEAK=str(c[3]))
    env.pop('FIRST_FIT',None)
    if len(c)==4 or c[4]:env['FIRST_FIT']='1'
    raw=''.join('17 '+' '.join(map(str,w[i][1]))+' 0\n'for i in ids)
    data=sp.check_output([x,*map(str,c[:3])],input=raw.encode(),env=env)
    ans=[None if r==b'x'else list(map(int,r.split()))for r in data.splitlines()]
    assert len(ans)==len(ids)
    return ans
def good(a,c):
    return a is not None and len(a)==8 and 0<=a[1]<=c[1] and 0<=a[4]<c[0] and a[-2:]==[0,1]
def pilot(d,x):
    start=cpu();w=load(d)
    ids=range(11,len(w),1111)
    for L in (14,16,18,19):
        for style in (0,1):
            c=[12000,L,style,4]
            t=cpu();a=test(x,ids,c,w)
            print(c,len(ids),Counter('x'if not r else 'closed' if good(r,c)else 'open'for r in a),round(cpu()-t,4),flush=True)
    print('cpu',cpu()-start)
if __name__=='__main__':pilot(Path(sys.argv[1]),Path(sys.argv[2]))
