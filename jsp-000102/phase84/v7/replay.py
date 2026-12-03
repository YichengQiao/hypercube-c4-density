"""Rebuild with Linux/WSL GCC C++20 and Python 3.10+."""
from pathlib import Path
import subprocess as sp,sys,tempfile,json
D=Path(__file__).resolve().parent
sizes={'large':[31855],'single':[128000,128000,128000,129138]}
def load(k):return json.loads((D/f'{k}.json').read_bytes())
def check():
    for q,s in sizes.items():
        a=nodes=masks=0
        for freeze in s:
            prior=a
            for x,n,k,sg,*v in load(f'{q}-{prior}')['checked']:
                assert x==a and v[-1]==[] and v[-2][-1]==0
                nodes+=sum(t[1]for t in v[:-1]);masks+=k;a+=n
            assert a==prior+freeze
        assert a==load(q)['checked'][0][-1]==load(f'independent-{q}')['checked'][1][0]
        print(q,a,masks,nodes)
    for name in sorted(D.glob('pilot*.json')):
        k=name.stem[5:]
        for z,(r,h,_)in load('pilot'+k)['checked'].items():
            s,g,_=load('geo'+k)['checked'][z]
            assert r[:4]==s[:4]and h==g
def run(t):
    def invoke(script,*v):sp.run([sys.executable,'-B',D/f'{script}.py',t,*map(str,v)],check=True)
    for i,zn in enumerate(['36','35','25','26','15','17','16']):
        invoke('geo',*zn,*([]if i==0 else ['--reuse']))
    for b,seq in sizes.items():
        invoke('solve',b,'join')
        start=0
        for n in seq:
            invoke('solve',b,start,n)
            start+=n
    invoke('independent')
    invoke('sample')
    invoke('lookup')
if __name__=='__main__':
    if not __debug__:raise ValueError
    if '--summary'not in sys.argv:
        with tempfile.TemporaryDirectory()as td:run(Path(td))
    check()
