"""Replay all successful scores on the uncompressed tables, then the weak decisions."""
from finish import *
from sweep import good
import os,subprocess,best
def main(path,t,summary):
    st=geo.cpu()
    if not summary:
        assert 'FIRST_FIT' not in os.environ
        w=words(path);exe=build(t,'scalar')
    left=list(range(3027));hashes=[]
    for k in ('sweep','deep','best'):
        d=json.load(gzip.open(D/(k+'.gz')))
        hashes.append(d['words'])
        if not summary:assert d['words']==geo.sha(str(w).encode())
        for cfg,rows,tail in d['checked']:
            assert left==[i for i,r in rows] and tail==[i for i,r in rows if not good(cfg,r)]
            closed=[(i,r)for i,r in rows if good(cfg,r)]
            left=tail
            if not (summary or not closed):
                fn=best.run if k=='best' else run
                res=fn(exe,w,[i for i,r in closed],cfg)
                assert [(i,r)for i,r in res['checked'][1]]==closed
    assert len(set(hashes))==1 and len(left)==16
    if not summary:
        for cmd in (['weak.py',str(path)],['tails.py']):
            subprocess.run([sys.executable,'-B',*cmd],cwd=D,check=True)
    import tails
    count=len(list(tails.cases()))
    assert count==123==len(tails.file('verified')['checked'])==len(tails.file('proofs')['checked'])
    print('scores',3027-len(left),'patterns',len(left),'verified CNFs',count,'CPU',geo.cpu()-st)
if __name__=='__main__':
    if not __debug__:raise ValueError
    with tempfile.TemporaryDirectory()as t:main(Path(sys.argv[1]).resolve(),Path(t),'--summary'in sys.argv)
