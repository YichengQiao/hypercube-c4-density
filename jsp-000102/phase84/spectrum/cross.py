"""Reconstruct quota-compatible far domains and reuse the physical main-cut test."""
from prism import *
import opposite
def label(k):
    weights=Counter()
    for r in data(99):
        vals=set(it.permutations(x.bit_count()for x in r[:6]))
        assert r[6]%len(vals)==0
        for v in vals:weights[v]+=r[6]//len(vals)
    q=spec(k);arms=[]
    for u,a in weights.items():
        w=tuple(85-x-y for x,y in zip(q,u))
        if w in weights and u<w:arms.append([u,w,a,weights[w]])
    return dict(q=q,far=arms)
def adapt():
    s=(root/'phase83/loose/opposite.py').read_text().split("if __name__=='__main__':")[0]
    s=s[s.index('def run('):]
    s=s.replace("json.loads((root/'phase82/forty/ledger.json').read_bytes())['spectra'][k]","make_label(k)")
    s=s.replace('if (t,k)in [(101,7),(101,2)]or t>=102:', 'if True:').replace('str(5+(t>=102))','str(4)')
    env={**globals(),'make_label':label}
    exec(s,env)
    return env['run']
run=adapt()
if __name__=='__main__':
    d=Path(sys.argv[1])
    if sys.argv[2]=='prep':opposite.build(d)
    else:run(d,Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),
         sys.argv[sys.argv.index('--gpu')+1:][:2]if '--gpu'in sys.argv else None)
