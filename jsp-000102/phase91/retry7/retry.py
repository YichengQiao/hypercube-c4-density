"""Recompute the 12,814 open arrays of base 6 in separately capped native workers."""
from pathlib import Path
import sys,inspect
Z=Path(__file__).resolve().parent
sys.path.insert(0,str(Z.parent/'base7'))
from solve import *
def worker():
 a=source()
 assert a.count(b'64000000')==1
 return a.replace(b'64000000',b'24000000')
def run(d):
 t=cpu()
 p=setup(d);src=worker()
 rec='--record'in sys.argv;replay='--full'in sys.argv
 assert not(rec and replay)
 if rec or replay:old.compile(d,src)
 raw=inspect.getsource(old.measure)
 assert raw.count('2350<<20')==2
 ctx=old.measure.__globals__.copy()
 exec(raw.replace('2350<<20','1480<<20'),ctx)
 measure=ctx['measure']
 h,r=engine.prepare_input(p,[6]);assert len(r)==12814
 done={};stats={};failures=[]
 def inspect_row(file,z):
    sub=sweep.check(z,h,r,src)
    assert all(done.get(j,2)==2 for j in sub)
    done.update(sub)
    stats[file.name]=dict(size=len(sub),steps=sum(w[-2]for w in z['checked']['rows']),
                         capped=sum(x==2 for x in sub.values()),sha256=digest(file.read_bytes()),cpu=z['cpu'],peak_kib=z['peak_kib'])
 for file in sorted(Z.glob('batch-*.gz')):
    z=json.load(gzip.open(file))
    inspect_row(file,z)
    if replay:
       out=measure(d,h,r,z['ids'],z['checked']['limit'],300,6)
       out['checked']['source_sha256']=digest(src)
       assert out['checked']==z['checked']
 def process(ix,limit):
    secs=int(255-(cpu()-t))
    if not ix or secs<=5:return
    z=measure(d,h,r,ix,limit,secs,6)
    if z['checked']['rc']:
       failures.append(dict(cpu=z['cpu'],size=len(ix),peak_kib=z['peak_kib'],code=z['checked']['rc']))
       if z['checked']['rc']==-9 or len(ix)<2:return
       assert 'alloc' in str(z['checked']['bank'])
       a=len(ix)//2
       process(ix[:a],limit);process(ix[a:],limit);return
    z['ids']=ix;z['checked']['source_sha256']=digest(src)
    f=Z/('batch-%03d.gz'%len(stats));assert not f.exists()
    f.write_bytes(gzip.compress(json.dumps(z).encode(),mtime=0));inspect_row(f,z)
 def key(j):
    a=p[0][j];eps=a[5]
    if 2 in eps:
       i=eps.index(2);return (1+i,(a[i],))
    return 0,(eps,a[:4])
 if rec:
    for k in range(5):process(sorted([j for j in r if j not in done and key(j)[0]==k],key=key),300000000)
    for k in range(5):process(sorted([j for j in r if done.get(j)==2 and key(j)[0]==k],key=key),1500000000)
 pending=[j for j in r if done.get(j,3)]
 print(len(pending),'open',cpu()-t,'CPU')
 f=Z/'summary.json'
 x=dict(code=6,word=hex(p[-1][6]),pending=pending,arrays=len(r),stats=stats)
 if rec:f.write_text(json.dumps(dict(checked=x,cpu=cpu()-t,failures=failures),indent=2)+'\n')
 else:assert x==json.loads(f.read_text())['checked']
if __name__=='__main__':
 if not __debug__:raise ValueError
 with tempfile.TemporaryDirectory()as tmp:run(Path(tmp))
