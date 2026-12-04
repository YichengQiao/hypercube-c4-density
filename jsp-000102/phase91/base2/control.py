"""Compare a full scalar source decision with both vectorized reruns."""
from replay import *
def go(d):
 t=cpu()
 cat=json.load(gzip.open(P/'records.gz'))
 p,z=plans(d)
 h,r=engine.prepare_input(p[z[57]],[57])
 old.compile(d,wide.source())
 for a in (1,2):
    x=cat[f't57{a}-0000.json.gz']
    assert digest(model.source())==x['checked']['source_sha256']
    y=old.measure(d,h,r,x['ids'],x['checked']['limit'],180,57)
    y['checked']['source_sha256']=digest(model.source())
    assert y['checked']==x['checked']
 print('CPU',cpu()-t)
if __name__=='__main__':
 if not __debug__:raise ValueError
 with tempfile.TemporaryDirectory()as tmp:go(Path(tmp))
