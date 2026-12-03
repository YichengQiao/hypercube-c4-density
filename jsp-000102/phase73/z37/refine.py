"""Rebuild exact 37-crossing charts for the problematic compressed rows."""
from large import *
def run(o):
    p=o.work;t=cpu()
    if not(p/'tight').exists():
        subprocess.run(['g++','-O3','-std=c++20','-march=native',D/'tight.cpp','-o',p/'tight'],check=True)
    ck=json.loads((D/'large0.json').read_text())['checked']
    assert ck['insha']==seal(p/'stream1')
    needed=set(ck['missing'])
    if o.other:
        alternate=json.loads((D/'large1.json').read_text())['checked']
        assert all(ck[k]==alternate[k]for k in ['cases','insha','pairhash'])
        assert ck['totals'][:2]==alternate['totals'][:2]
        needed=set(alternate['missing'])-needed
    with (p/'stream1').open('rb')as fd:data=[r for i,r in enumerate(fd)if i in needed]
    assert len(data)==len(needed)
    target=p/('stream4'if o.other else 'stream3')
    with target.open('wb')as out:
        subprocess.run([p/'tight','37'],input=b''.join(data),stdout=out,check=True)
    print(len(data),seal(target),cpu()-t,flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--work',type=Path,required=True)
    a.add_argument('--other',action='store_true')
    run(a.parse_args())
