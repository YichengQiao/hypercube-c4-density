"""Coverage, common graph projection and attribution, optionally physical reruns."""
from run6 import *
sys.path.insert(0,str(J/'phase87/q3'))
import turbo,pay,bands,physical6,sieve6
def collect(d,partial):
 P=plans(d);m,b,c,L,B=P
 digests={sh(s.source()):s.__name__ for s in (turbo,pay,bands)}
 result=Counter();impl=Counter()
 names=[];rows=[]
 part=partition();stats=json.loads((HERE/'stats.json').read_text())
 assert len(part)==len(stats)==108 and len(m)==24424
 assert sorted(i for ids,*_ in part for i in ids)==list(range(281))
 data=json.loads((HERE/'sieve.json').read_text())['checked']
 assert data['indices']==sh(repr(m).encode()) and data['output']==sh(gzip.decompress((HERE/'survived.gz').read_bytes()))
 for i,(ids,n,hole,checks)in enumerate(part):
    v,h,r=choose(P,i)
    assert stats[i]==v
    todo=set(r);caps=set()
    info=Counter()
    for f in sorted(HERE.glob('g%03d-*.json.gz'%i)):
       names.append(f.name)
       z=json.load(gzip.open(f));out=z['checked']
       assert z['info']==v and out['rc']==0
       assert set(z['ids'])<=todo and out['source_sha256']in digests
       focus.check(z,h,r,out['source_sha256'])
       impl[digests[out['source_sha256']]]+=1
       info['shards']+=1;info['cpu_ms']+=round(1000*z['cpu'])
       result['peak_kib']=max(z['peak_kib'],result['peak_kib'])
       for j,t,k,a,x in out['rows']:
          assert x in (0,1,2)
          info['steps']+=a
          info['leaves']+=t
          info['coherent']+=k
          info['capped']+=int(x==2)
          info['potential']+=int(x==1)
          if not x:todo.remove(j)
          if x==2:caps.add(j)
    if not partial and caps:
        assert i in [1,67,81]
        k=json.load(gzip.open(HERE/'control.json.gz'))if i==67 else json.loads((HERE/'late.json').read_text())[int(i==81)]
        z=focus.check(k,h,r,sh(focus.source()))
        assert not any(z.values())and caps<=z.keys()
    info.update(arrays=len(r),labels=len(ids),open=len(todo),closed_labels=0 if todo else len(ids))
    result.update(info)
    rows.append(dict(group=i,members=ids,**info))
    if todo:print('open',i,len(todo),flush=True)
 assert sorted(names)==sorted(f.name for f in HERE.glob('g*-*.json.gz'))
 print(result,impl,flush=True)
 assert result['arrays']==994923
 return dict(summary=result,workers=impl,groups=rows)
def driver(a,d):
 import lockinputs
 st=prep.cpu();lockinputs.check();assert physical6.check()==44
 if a.full or a.prices:
    assert prep.get(d,6)==json.load(gzip.open(HERE/'prices.json.gz'))
 if a.full or a.prices or a.sieve:sieve6.run(d)
 obj=collect(d,a.partial)
 if not a.partial:
    assert not obj['summary']['open']
    f=HERE/'verified.json'
    if a.record:f.write_text(json.dumps(obj,indent=1)+'\n')
    else:assert obj==json.loads(f.read_text())
 if a.full:
    main(argparse.Namespace(groups=range(108),summary=False,record=False,turbo=False,pay=False),d)
 print('cpu',prep.cpu()-st)
if __name__=='__main__':
 if not __debug__:raise RuntimeError('assertions required')
 p=argparse.ArgumentParser()
 for name in ('record','prices','sieve','full','partial'):p.add_argument('--'+name,action='store_true')
 a=p.parse_args()
 with tempfile.TemporaryDirectory()as t:driver(a,Path(t))
