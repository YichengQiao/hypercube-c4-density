"""Reconstruct the two complete restored-source decisions, optionally in full."""
from try2 import *
from run2 import sweep,digest
import argparse
def go(d,full=False,record=False):
 t=cpu();x=json.load(gzip.open(T/'input.gz'))
 assert x['F']==products(2)[:6]
 if full:assert x==screen(d,2,0,6)
 p=inp(d,2,x);assert digest(x['active'].encode())==x['stats']['output']
 assert digest(repr(p[0]).encode())==x['stats']['indices']
 src=source()
 if full:old.compile(d,src)
 result=[]
 for i in (0,4):
    h,r=engine.prepare_input(p,[i]);seen=set()
    z=dict(index=i,base=hex(p[-1][i]),initial=x['stats']['prior'][i],active=len(r),closed=0,
           steps=0,maximum=0,peak=0,cpu=0.)
    for a in (1,2):
       ix=[j for j in r if max(p[0][j][5])==a]
       v=json.load(gzip.open(T/f'b{i}g{a}.gz'))
       assert ix==v['ids']
       w=sweep.check(v,h,r,src)
       assert not any(w.values()) and not set(w)&seen
       seen.update(w)
       if full:
          f=old.measure(d,h,r,ix,v['checked']['limit'],500,i)
          f['checked']['source_sha256']=digest(src)
          assert f['checked']==v['checked']
       z['closed']+=len(ix)
       z['steps']+=sum(t[-2]for t in v['checked']['rows'])
       z['maximum']=max(z['maximum'],max(t[-2]for t in v['checked']['rows']))
       z['peak']=max(z['peak'],v['peak_kib']);z['cpu']+=v['cpu']
    assert seen==set(r)
    result.append(z)
 path=T/'summary.json'
 if record:
    assert not path.exists()
    path.write_text(json.dumps(result,indent=2)+'\n')
 else:assert result==json.loads(path.read_text())
 print(result);print('CPU',cpu()-t)
if __name__=='__main__':
 if not __debug__:raise ValueError
 parser=argparse.ArgumentParser()
 parser.add_argument('--full',action='store_true')
 parser.add_argument('--record',action='store_true')
 a=parser.parse_args()
 with tempfile.TemporaryDirectory()as tmp:go(Path(tmp),a.full,a.record)
