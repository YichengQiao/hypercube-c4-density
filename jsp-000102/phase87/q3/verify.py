"""Default reconstructs both projection lists and checks every recorded row."""
from run3 import *
sys.path.insert(0,str(HERE))
import turbo,fast,engine
def audit(d):
 sp.run(['g++','-O3','-std=c++20','-march=native',HERE/'audit.cpp','-o',d/'audit'],check=True)
 assert sp.check_output([d/'audit',d]).strip()==b'1475556 970484 885636'
def collect(d):
 m,b,c,L=load(d);P=pairs(d,m)
 src={sh(f()):n for f,n in [(focus.source,'scalar'),(engine.source,'base'),(fast.source,'wide'),(turbo.source,'turbo')]}
 result=Counter();curr=Counter();rows=[];names=[]
 part=partition();plans=json.loads((HERE/'stats.json').read_text())
 assert len(m)==17132 and len(part)==len(plans)==33
 assert sorted(i for ids,*_ in part for i in ids)==list(range(99))
 for i,(idx,_,_,_)in enumerate(part):
    v,h,r=choose(d,m,b,c,L,i,P);assert v==plans[i]
    assert all(min(row[6:10])>0 for row in r.values())
    req=set(r);info=Counter()
    for f in sorted(HERE.glob('g%02d-*.json.gz'%i)):
       names.append(f.name)
       z=json.load(gzip.open(f));out=z['checked']
       assert z['info']==v and out['rc']==0
       ids=z['ids'];assert set(ids)<=req
       assert out['source_sha256']in src
       status=focus.check(z,h,r,out['source_sha256'])
       curr[src[out['source_sha256']]]+=1
       info['shards']+=1;info['cpu_ms']+=round(1000*z['cpu'])
       result['peak_kib']=max(z['peak_kib'],result['peak_kib'])
       for j,t,k,n,x in out['rows']:
          assert x in (0,2) and j in req
          info['steps']+=n
          info['leaves']+=t
          info['coherent']+=k
          info['capped']+=int(x==2)
          if not x:req.remove(j)
    info.update(arrays=len(r),labels=len(idx),open=len(req))
    result.update(info)
    rows.append(dict(group=i,members=idx,side=v['side'],pairs=v['pairs'],**info))
    print(i,len(r),len(req),len(idx),info['steps'],flush=True)
 assert sorted(names)==sorted(f.name for f in HERE.glob('g*-*.json.gz'))
 print(result,curr,flush=True)
 return dict(summary=result,workers=curr,groups=rows)
def driver(args,d):
 st=prep.cpu()
 import physical,lockinputs
 lockinputs.check()
 assert physical.check()==47
 if args.full:
    pre=prep.get(d,3)
    assert pre==json.load(gzip.open(HERE/'prices.json.gz'))
 if not args.dir:
    make(d);audit(d)
 obj=collect(d)
 if not args.partial:
    assert not obj['summary']['open']
    file=HERE/'verified.json'
    if args.record:file.write_text(json.dumps(obj,indent=2)+'\n')
    else:assert obj==json.loads(file.read_text())
 if args.full:
    main(argparse.Namespace(dir=d,groups=range(33),summary=False,record=False,scalar=args.scalar),d)
 print('cpu',prep.cpu()-st)
if __name__=='__main__':
 if not __debug__:raise RuntimeError('assertions required')
 p=argparse.ArgumentParser()
 p.add_argument('--dir',type=Path)
 for name in ('record','scalar','full','partial'):p.add_argument('--'+name,action='store_true')
 a=p.parse_args()
 if a.dir:
    assert not a.full
    driver(a,a.dir)
 else:
    with tempfile.TemporaryDirectory()as t:driver(a,Path(t))
