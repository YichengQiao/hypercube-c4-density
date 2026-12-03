"""Default checks the small ledger and all tickets. --full uses only CPU."""
from pathlib import Path
import argparse,subprocess,sys,tempfile
D=Path(__file__).resolve().parent
def run(p,*args):
 print('Running',p,*args,flush=True)
 subprocess.run([sys.executable,'-B',str(D/p),*map(str,args)],check=True)
def replay(w,device):
    src,g,d=[w/x for x in ('old','host','job')]
    for v in (src,g,d):v.mkdir()
    run('../../phase74/far/build.py',src)
    if device:subprocess.run(['nvcc','-std=c++17','--ptx',src/'filter.cu','-o',src/'f.ptx'],check=True)
    else:(src/'f.ptx').touch() # phase78 copies this filename; host never loads it.
    run('../../phase78/facet/bounded.py',src,g)
    run('generate.py',d)
    run('deficit.py',d,'prep')
    run('verify.py',d)
    run('deficit.py',d,0)
    run('multi.py',d,6)
    run('physical.py',d)
    run('physical.py',d,11,12)
    run('far.py',d,g,'prep',*([]if device else ['--host']))
    run('simd.py',d,g)
    for k in [0,1,2,3,4,5,6,10,11,12]:
       run('far.py',d,g,k,'--host',*(['--simd']if k==12 else []))
       if device:run('far.py',d,g,k)
    run('tail.py',d)
    if device:
       run('sample.py',d,12)
       run('ledger.py',d)
if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('--full',action='store_true');p.add_argument('--device',action='store_true')
 o=p.parse_args()
 run('ledger.py');run('tail.py')
 if o.full or o.device:
    with tempfile.TemporaryDirectory()as t:replay(Path(t),o.device)

