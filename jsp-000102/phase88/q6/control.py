"""Recheck difficult cases without the new costs or placement optimizations."""
from run6 import *
import lockinputs
def run(d):
  t=prep.cpu()
  lockinputs.check()
  P=plans(d)
  g=67
  v,h,r=choose(P,g)
  cases=[]
  for q in range(1,6):
    b=gzip.open(HERE/f'g{g:03d}-{q:03d}.json.gz')
    s=json.load(b)
    y=focus.check(s,h,r,s['checked']['source_sha256'])
    assert all(k==0 for k in y.values())
    # Every original capped row, plus rows with most measured steps
    # in the four possible locations of the single gap-two chamber.
    a=sorted(y) if q==1 else sorted(u[0]for u in sorted(s['checked']['rows'],key=lambda u:u[3])[-4:])
    cases.extend(a)
  assert len(cases)==len(set(cases))==348
  S=focus.source()
  old.compile(d,S)
  z=old.measure(d,h,r,sorted(cases),80000000,100,'control')
  z['checked']['source_sha256']=sh(S);z['ids']=sorted(cases)
  y=focus.check(z,h,r,sh(S))
  assert all(k==0 for k in y.values())
  z['total_cpu']=prep.cpu()-t
  f=HERE/'control.json.gz'
  if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(z).encode(),mtime=0))
  else:assert json.load(gzip.open(f))['checked']==z['checked']
  print('CPU',z['total_cpu'])
if __name__=='__main__':
  with tempfile.TemporaryDirectory()as td:run(Path(td))
