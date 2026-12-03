"""Resumable exact searches over a four-label component, using the checked accelerator.
Default: replay sealed shards in a fresh temporary directory.
"""
import tempfile,argparse,sys,gzip,json,hashlib
from pathlib import Path
from locks import check_sources
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'links'))
import cached
old=cached.old
def digest(x):return hashlib.sha256(x).hexdigest()
def load(code,d):
 ids=tuple(cached.select(code))
 assert len(ids) in (1,4)
 old.IDS=ids if len(ids)==4 else ids*4
 head,rows,m=old.start(d)
 groups={}
 for i,r in rows.items():
    eps=m[i][5]
    k=0 if max(eps)==1 else 1+eps.index(2)
    groups.setdefault(k,[]).append(i)
 return ids,head,rows,groups
def check(out,head,rows,sh):
 z=out['checked'];ix=out['ids']
 assert all(j in rows for j in ix) and len(set(ix))==len(ix)
 raw=' '.join(map(str,[*head,len(ix),*old.it.chain.from_iterable(rows[j]for j in ix)]))
 assert z['input_sha256']==digest(raw.encode()) and z['source_sha256']==sh
 assert z['rc']==0 and [r[0]for r in z['rows']]==ix
 for j,a,b,n,y in z['rows']:
    assert 0<=n<=z['limit']+1 and (y==2)==(n>z['limit']) and y in (0,1,2)
 return {r[0]:r[-1]for r in z['rows']}
def run(d,a,code,sh,start):
 ids,head,rows,groups=load(code,d)
 import focus
 registry={digest(g()):g for g in (focus.original,focus.source)}
 current=sh
 done={};files=sorted(HERE.glob('b%d-*.json.gz'%code))
 for path in files:
    out=json.load(gzip.open(path))
    prior=out['checked']['source_sha256']
    assert prior in registry
    status=check(out,head,rows,prior)
    assert all(done.get(j,2)==2 for j in status)
    done.update(status)
    if not (a.record or a.summary):
       if prior!=current:
          old.compile(d,registry[prior]())
          current=prior
       x=old.measure(d,head,rows,out['ids'],out['checked']['limit'],1500,path.name)
       x['checked']['source_sha256']=prior
       assert x['checked']==out['checked']
 if current!=sh:old.compile(d,registry[sh]())
 seq=len(files)
 if a.record:
    def process(k,ix):
       nonlocal seq
       secs=int(a.cpu+start-old.cpu()-3)
       if not ix or secs<8:return
       out=old.measure(d,head,rows,ix,a.limit,secs,(code,k))
       if out['checked']['rc']:
          print('uncredited shard',len(ix),'error',out['checked']['rc'],out['checked']['bank'],flush=True)
          if out['checked']['rc']==-9:return
          assert len(ix)>1 and any('alloc' in x for x in out['checked']['bank'])
          # Split by a contiguous range of quota indices to reduce the bank.
          h=1+k if k else 2
          ix=sorted(ix,key=lambda j:(rows[j][h],j))
          process(k,ix[:len(ix)//2]);process(k,ix[len(ix)//2:])
          return
       out['checked']['source_sha256']=sh
       out['ids']=ix
       done.update(check(out,head,rows,sh))
       path=HERE/('b%d-%04d.json.gz'%(code,seq));seq+=1
       assert not path.exists()
       path.write_bytes(gzip.compress(json.dumps(out).encode(),mtime=0))
       print(path.name,out['checked']['bank'],old.cpu()-start,flush=True)
    for k in sorted(groups):
       ix=[j for j in groups[k]if j not in done or (a.retry and done[j]==2)]
       if a.k is not None and k!=a.k:continue
       if a.n:ix=sorted(ix,key=lambda j:(rows[j][k+1 if k else 2],j))
       for b in range(0,len(ix),a.n or max(1,len(ix))):
           process(k,ix[b:b+(a.n or len(ix))])
 missing=[j for j in rows if done.get(j,3)!=0]
 print(ids,len(rows),'unknown',len(missing),'first',missing[:50],flush=True)
 return missing
def main(d):
 check_sources()
 p=argparse.ArgumentParser()
 p.add_argument('codes',type=int,nargs='+')
 p.add_argument('--cpu',type=int,default=400)
 p.add_argument('--limit',type=int,default=250000000)
 p.add_argument('--retry',action='store_true')
 p.add_argument('--k',type=int)
 p.add_argument('--n',type=int)
 g=p.add_mutually_exclusive_group()
 g.add_argument('--record',action='store_true')
 g.add_argument('--summary',action='store_true')
 a=p.parse_args()
 assert 0<a.limit<2**31-1
 t=old.cpu();s=cached.st()
 if not a.summary:old.compile(d,s)
 r={code:run(d,a,code,digest(s),t)for code in a.codes}
 print('CPU',old.cpu()-t,'missing counts',list(map(len,r.values())),flush=True)
 if not a.record:assert not any(r.values())
if __name__=='__main__':
 if not __debug__:raise ValueError()
 with tempfile.TemporaryDirectory()as d:main(Path(d))
