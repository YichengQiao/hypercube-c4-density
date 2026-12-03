"""Independent implementation control on all cap retries outside group 67."""
from run6 import *
import lockinputs
def run(d):
 t=prep.cpu();lockinputs.check()
 P=plans(d);S=focus.source()
 old.compile(d,S)
 out=[]
 for g in [1,81]:
  v,h,r=choose(P,g)
  need,closed=set(),set()
  for f in sorted(HERE.glob(f"g{g:03d}-*.json.gz")):
   s=json.load(gzip.open(f))
   yy=focus.check(s,h,r,s['checked']['source_sha256'])
   need.update(j for j,k in yy.items()if k==2)
   closed.update(j for j,k in yy.items()if not k)
  assert need and need<=closed
  z=old.measure(d,h,r,sorted(need),1500000000,60,'control')
  z['checked']['source_sha256']=sh(S);z['ids']=sorted(need)
  assert not any(focus.check(z,h,r,sh(S)).values())
  out.append(z)
 f=HERE/'late.json'
 if '--record' in sys.argv:f.write_text(json.dumps(out,indent=1)+'\n')
 else:assert [u['checked'] for u in out]==[u['checked'] for u in json.loads(f.read_text())]
 print('CPU',prep.cpu()-t)
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as td:run(Path(td))
