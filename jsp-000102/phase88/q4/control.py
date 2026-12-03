"""Independent physical orientation and a scalar matching repeat."""
from search import *
import tight

def slot(x,k):
 return (x % (1<<k)) | ((x>>(k+1))<<k)
def unpacked(g):
 c=[[0]*5 for i in range(4)]
 joins=[0]*4
 for x in range(128):
    for i in range(7):
       if x>>i&1:continue
       b=g>>(64*i+slot(x,i))&1
       if i<2:joins[2*i+(x>>(1-i)&1)]|=b<<(x>>2)
       else:c[x&3][i-2]|=b<<slot(x>>2,i-2)
 return list(map(tuple,c)),joins
def geometry(ps,p):
 F=p[-1];forms=set()
 for i in range(7):
    for j in range(i):
       for x in range(128):
          if x&(1<<i|1<<j):continue
          forms.add(sum(1<<(64*k+slot(v,k))for k,v in
                     [(i,x),(i,x|1<<j),(j,x),(j,x|1<<i)]))
 assert len(forms)==672 and len(F)==len(set(F))==184
 for i,g in enumerate(F):
    assert not any(f&g==f for f in forms)
    assert p[2][i]==unpacked(g)
 for r in ps.values():
    common=old.reduce(old.and_,(F[i]for i in r['ids']))
    assert old.chart(common)==unpacked(common)
 return len(set(z&((1<<384)-1)for z in F))
def main(d):
 t=cpu();p=getp(d)
 ps=json.loads((HERE4/'plans.json').read_text())
 dimensions=geometry(ps,p);assert dimensions==158
 k=73
 head,rows=engine.prepare_input(p,ps[str(k)]['ids'])
 z=json.load(gzip.open(HERE4/('t%d-0000.json.gz'%k)))
 assert set(rows)==set(z['ids'])
 scalar=fast.src()
 old.compile(d,scalar)
 v=old.measure(d,head,rows,z['ids'],z['checked']['limit'],80,k)
 r0=z['checked'].copy()
 assert r0.pop('source_sha256')==digest(tight.worker(k))
 assert v['checked']==r0
 q=dict(sheets=dimensions,facets=len(p[-1]),components=len(ps),squares=672,scalar=digest(scalar),
        component=k,arrays=len(rows),output=digest(json.dumps(r0).encode()))
 k=5
 head,rows=engine.prepare_input(p,ps[str(k)]['ids'])
 z=json.load(gzip.open(HERE4/'t5-0004.json.gz'))
 target=sweep.check(z,head,rows,tight.worker(k))
 v=old.measure(d,head,rows,z['ids'],z['checked']['limit'],100,k)
 r1=v['checked']
 assert r1['rc']==0 and r1['input_sha256']==z['checked']['input_sha256']
 assert {r[0]:r[-1]for r in r1['rows']}==target
 assert all(status==0 for status in target.values())
 q['without_tightening']=dict(component=k,arrays=len(target),bank=r1['bank'],
                             output=digest(json.dumps(r1).encode()))
 f=HERE4/'control.json'
 out=dict(checked=q,cpu=cpu()-t,peak_kib=v['peak_kib'])
 print(out)
 if '--record'in sys.argv:f.write_text(json.dumps(out,indent=1)+'\n')
 else:assert q==json.loads(f.read_text())['checked']
if __name__=='__main__':
 if not __debug__:raise ValueError()
 with tempfile.TemporaryDirectory()as d:main(Path(d))
