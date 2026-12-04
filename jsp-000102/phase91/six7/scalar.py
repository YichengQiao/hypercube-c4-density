"""A scalar control for four individual labels with shared original screening."""
from run7 import *
def go(d):
 t=cpu()
 p,A=loadp(d)
 ids=list(range(124,128));assert ids in A
 src=engine.source();old.compile(d,src)
 out=[]
 for i in ids:
    head,rows=engine.prepare_input(p,[i])
    z=old.measure(d,head,rows,sorted(rows),200000000,20,i)['checked']
    assert z['rc']==0 and all(r[-1]==0 for r in z['rows'])
    out.append([i,len(rows),sum(r[-2]for r in z['rows']),z['input_sha256'],digest(json.dumps(z,sort_keys=True).encode())])
 data=dict(checked=dict(src=digest(src),rows=out),cpu=cpu()-t)
 f=P/'scalar.json'
 if '--record'in sys.argv:f.write_text(json.dumps(data,indent=2)+'\n')
 else:assert json.loads(f.read_text())['checked']==data['checked']
if __name__=='__main__':
 if not __debug__:raise ValueError
 with tempfile.TemporaryDirectory()as d:go(Path(d))
