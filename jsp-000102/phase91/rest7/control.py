"""Repeat the only initially capped base-15 row with scalar pair comparisons."""
from solve7 import *
def check(d):
 t=cpu();p=setup(d)
 h,r=engine.prepare_input(p,[15])
 z=json.load(gzip.open(W/'b15-006.gz'))
 ix=z['ids']
 assert len(ix)==1 and not z['checked']['rows'][0][-1]
 s=wide.model.source().replace(b'64000000',b'36000000').replace(b'1500000',b'500000')
 old.compile(d,s)
 row=old.measure(d,h,r,ix,z['checked']['limit'],35,15)
 assert row['checked']['rows']==z['checked']['rows'] and row['checked']['rc']==0
 assert row['checked']['input_sha256']==z['checked']['input_sha256']
 row['checked']['source_sha256']=digest(s)
 g=W/'control.json'
 if '--record'in sys.argv:g.write_text(json.dumps(dict(checked=row['checked'],split=row['setup_search_cpu'],cpu=cpu()-t),indent=2)+'\n')
 else:assert json.loads(g.read_text())['checked']==row['checked']
if __name__=='__main__':
 if not __debug__:raise ValueError
 with tempfile.TemporaryDirectory()as tmp:check(Path(tmp))
