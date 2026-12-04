"""Bounded resumable worker for restored 303-edge bases at index 7."""
from pathlib import Path
import sys,inspect,argparse
W=Path(__file__).resolve().parent
sys.path.insert(0,str(W.parent/'base7'))
from solve import *
sys.path.insert(0,str(W.parent/'base2'))
import wide
def worker():
 s=wide.source()
 for x,y in [(64000000,36000000),(140000000,60000000),(1500000,500000)]:
    a=str(x).encode();assert s.count(a)==1
    s=s.replace(a,str(y).encode())
 return s
def run(d):
 t=cpu()
 cmd=argparse.ArgumentParser()
 cmd.add_argument('codes',type=int,nargs='*')
 cmd.add_argument('--cpu',type=int,default=230)
 cmd.add_argument('--memory',type=int,default=1160)
 cmd.add_argument('--limit',type=int,default=500000000)
 for o in ('full','record','summary','split'):cmd.add_argument('--'+o,action='store_true')
 a=cmd.parse_args()
 assert int(a.record)+int(a.summary)+int(a.full)<=1 and 0<a.limit<2000000001 and 0<a.memory<=2350
 p=setup(d);src=worker()
 if a.record or a.full:old.compile(d,src)
 raw=inspect.getsource(old.measure)
 assert raw.count('2350<<20')==2
 ctx=old.measure.__globals__.copy()
 exec(raw.replace('2350<<20',f'{a.memory}<<20'),ctx)
 measure=ctx['measure']
 codes=a.codes or sorted({int(f.name.split('-')[0][1:])for f in W.glob('b*.gz')})
 assert set(codes)<=set(range(32))-{2,6,8,10,12,27}
 allstats={};failures=[]
 for code in codes:
    h,r=engine.prepare_input(p,[code]);done={};stats={}
    def add(file,z):
       sub=sweep.check(z,h,r,src)
       assert all(done.get(j,2)==2 for j in sub)
       done.update(sub)
       stats[file.name]=dict(size=len(sub),steps=sum(w[-2]for w in z['checked']['rows']),
                    capped=sum(x==2 for x in sub.values()),sha=digest(file.read_bytes()),cpu=z['cpu'],peak=z['peak_kib'])
    for file in sorted(W.glob(f'b{code}-*.gz')):
       z=json.load(gzip.open(file));add(file,z)
       if a.full:
          out=old.measure(d,h,r,z['ids'],z['checked']['limit'],300,code)
          out['checked']['source_sha256']=digest(src)
          assert out['checked']==z['checked']
    def process(ix,cap):
       secs=int(a.cpu-(cpu()-t)-3)
       if not ix or secs<9:return
       z=measure(d,h,r,ix,cap,secs,code)
       if z['checked']['rc']:
          failures.append(dict(base=code,cpu=z['cpu'],size=len(ix),peak=z['peak_kib'],rc=z['checked']['rc']))
          if z['checked']['rc']==-9 or len(ix)<2:return
          assert 'alloc' in str(z['checked']['bank']),z['checked']['bank']
          mid=len(ix)//2
          process(ix[:mid],cap);process(ix[mid:],cap);return
       z['ids']=ix;z['checked']['source_sha256']=digest(src)
       file=W/('b%d-%03d.gz'%(code,len(stats)));assert not file.exists()
       file.write_bytes(gzip.compress(json.dumps(z).encode(),mtime=0));add(file,z)
    def key(j):
       q=p[0][j];eps=q[5]
       if 2 in eps:
          i=eps.index(2);return (1+i,(q[i],))
       return 0,(eps,q[:4])
    if a.record:
       for k in range(5):
          ids=sorted([j for j in r if j not in done and key(j)[0]==k],key=key)
          if a.split and len(ids)>150:
             mid=len(ids)//2
             process(ids[:mid],a.limit);process(ids[mid:],a.limit)
          else:process(ids,a.limit)
       for k in range(5):process(sorted([j for j in r if done.get(j)==2 and key(j)[0]==k],key=key),1900000000)
    pending=[j for j in r if done.get(j,3)]
    print(code,'pending',len(pending),cpu()-t,'CPU',flush=True)
    if stats:allstats[str(code)]=dict(word=hex(p[-1][code]),pending=pending,arrays=len(r),batches=stats)
    if a.record and a.cpu-(cpu()-t)<14:break
 path=W/'summary.json'
 if a.summary:path.write_text(json.dumps(allstats,indent=1)+'\n')
 elif not a.record:assert {k:v for k,v in json.loads(path.read_text()).items()if int(k)in codes}==allstats
 if a.record:print('uncredited attempts',failures,'cpu',cpu()-t)
if __name__=='__main__':
 if not __debug__:raise ValueError
 with tempfile.TemporaryDirectory()as tmp:run(Path(tmp))
