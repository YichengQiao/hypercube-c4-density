"""Full verification, without using external compiled objects."""
from geometry import *
import argparse
sys.path.insert(0,str(P.parent/'peel'))
import judge
def verify(d,opt):
    f=P/'geometry.json'
    if not opt.existing:
        q=sweep(d)
        assert q['checked']==json.loads(f.read_bytes())['checked']
    q=json.loads(f.read_bytes())['checked']
    (d/'keep').write_bytes((d/'all').read_bytes())
    (d/'full.json').write_text(json.dumps({'checked':{'distinct':{'keep':dict(rows=q['n'],sha256=q['sha256'])}}}))
    judge.P=d  # Only the source word table is redirected.
    a=argparse.Namespace(early=True,seconds=opt.seconds,sample=False,resume=False)
    out=judge.finish(d,a)
    f=P/'checked.json'
    if opt.record:f.write_text(json.dumps(out,separators=(',',':'))+'\n')
    assert out['checked']==json.loads(f.read_bytes())['checked']
    print(out['checked']['total'],out['cpu'])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--existing',type=Path)
    ap.add_argument('--seconds',type=int,default=400)
    ap.add_argument('--record',action='store_true')
    opt=ap.parse_args()
    with tempfile.TemporaryDirectory()as td:verify(opt.existing or Path(td),opt)

