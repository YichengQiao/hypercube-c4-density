"""Exchange the two counted-40 axes; select one entire reading per source."""
from price2 import *
import price2
def switched(d):
 F=[prep.swap(x) for x in products(2)]
 assert all(prep.swap(y)==x for x,y in zip(products(2),F))
 ctx=try2.__dict__.copy()
 ctx["products"]=lambda k:F
 exec(inspect.getsource(try2.screen),ctx)
 return ctx["screen"](d,2,0,60)
def physical_alt(d):
 x=json.load(gzip.open(P/'other.gz'))
 assert x['F']==[prep.swap(z)for z in products(2)]
 return test.screen67(inp(d,2,x))
def plan(d):
 ctx=price2.__dict__.copy();ctx['physical']=physical_alt
 exec(inspect.getsource(price2.cost),ctx)
 alt=ctx['cost'](d)
 base=json.loads((P/'plans.json').read_text())
 key=lambda v:v[-2]+3*v[-1]
 s=[min(([o,*v]for o,y in enumerate([base,alt])for v in y if v[0]==k),key=key) for k in range(60)]
 print('replacing',sum(x[0]for x in s),'costs',sum(map(key,base)),sum(map(key,s)))
 return sorted(s,key=key)
def run(d):
 t=cpu();x=switched(d)
 a='--record'in sys.argv;f=P/'other.gz'
 if a:
    assert not f.exists();f.write_bytes(gzip.compress(json.dumps(x).encode(),mtime=0))
 else:assert json.load(gzip.open(f))==x
 v=plan(d);print(v);f=P/'reading.json'
 if a:
    assert not f.exists();f.write_text(json.dumps(v)+'\n')
 else:assert json.loads(f.read_text())==v
 print('cpu',cpu()-t)
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as tmp:run(Path(tmp))
