"""Compress the three near streams together and apply host matching bounds."""
from near import *
from pack import parent,build
import shutil
def make(d,ix):
    t=cpu();w=time.monotonic()
    if '--reuse' not in sys.argv:build(d)
    near=json.loads((D/f'near{ix}.json').read_text())['checked']
    dest=d/f'cases{ix}';joint=d/f'joint{ix}'
    with joint.open('wb')as a:
        for r in near['streams']:
            f=d/(str(r['tag'])+'.out')
            assert sha(f)==r['sha']
            with f.open('rb')as s:shutil.copyfileobj(s,a)
    with joint.open('rb')as f,dest.open('wb')as a:
        z=subprocess.run([d/'cases','22','1'],stdin=f,stdout=a,stderr=subprocess.PIPE,check=True)
    message=z.stderr.decode().strip()
    print(message,flush=True)
    save_file(f'group{ix}',dict(text=message,sha=sha(dest)),t,w)
def scan(d,g,ix):
    parent.P=D
    assert sha(d/f'cases{ix}')==json.loads((D/f'group{ix}.json').read_text())['checked']['sha']
    parent.run(d,g,ix,'far'+str(ix))
if __name__=='__main__':
    d,g=map(Path,sys.argv[1:3]);ix=int(sys.argv[3])
    if '--scan' not in sys.argv:make(d,ix)
    if '--group' not in sys.argv:scan(d,g,ix)
