"""Default full rebuild or --summary receipt-only check."""
from pathlib import Path
import subprocess as sp,sys,tempfile,json
D=Path(__file__).resolve().parent
sizes=[160000]*4+[162667]
def load(k):return json.loads((D/f'{k}.json').read_bytes())
def check():
    a=nodes=masks=0
    for size in sizes:
        prior=a
        for x,n,k,_,*v in load(f'single-{prior}')['checked']:
            assert x==a and v[-1]==[] and v[-2][-1]==0
            nodes+=sum(t[1]for t in v[:-1]);masks+=k;a+=n
        assert a==prior+size
    q=load('audit')['checked']
    assert a==load('single')['checked'][0][-1]==q['literal'][0]
    assert q['literal'][-1]==0 and sum(q['raw'][-2:])==q['passed']
    assert q['literal'][:2]==load('radial')['checked'][1][:2]
    print(a,masks,nodes)
def run(t):
    def invoke(script,*v):sp.run([sys.executable,'-B',D/f'{script}.py',t,*map(str,v)],check=True)
    for n in range(4,8):
        invoke('geo',1,n,*([] if n==4 else ['--reuse']))
    invoke('solve','single','join')
    start=0
    for size in sizes:
        invoke('solve','single',start,size)
        start+=size
    for k in ('audit','radial','lookup'):invoke(k)
if __name__=='__main__':
    if not __debug__:raise ValueError
    if '--summary'not in sys.argv:
        with tempfile.TemporaryDirectory()as td:run(Path(td))
    check()
