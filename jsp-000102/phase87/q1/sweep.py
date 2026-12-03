"""Deterministic physical decisions. Incomplete workers are ignored."""
from engine import *
import argparse
import fast
def check(z,head,rows,src):
 data=z['checked'];ix=z['ids']
 raw=' '.join(map(str,[*head,len(ix),*it.chain.from_iterable(rows[j]for j in ix)]))
 assert digest(raw.encode())==data['input_sha256'] and data['source_sha256']==digest(src)
 assert data['rc']==0 and [r[0]for r in data['rows']]==ix and len(set(ix))==len(ix)
 for j,a,b,n,q in data['rows']:
    assert q in (0,1,2) and (q==2)==(n>data['limit'])
 return {j:y for j,a,b,n,y in data['rows']}
def run(d,params,plan,code,src,a,t):
 head,rows=prepare_input(params,plan['ids'])
 assert len(rows)==plan['arrays']
 done={}
 files=sorted(HERE.glob('t%d-*.json.gz'%code)); seq=len(files)
 for f in files:
    z=json.load(gzip.open(f))
    checker=src if digest(src)==z['checked']['source_sha256']else source()
    subset=check(z,head,rows,checker)
    assert all(done.get(j,2)==2 for j in subset)
    done.update(subset)
    if not a.record and not a.summary:
       out=old.measure(d,head,rows,z['ids'],z['checked']['limit'],1200,code)
       out['checked']['source_sha256']=digest(checker)
       assert out['checked']==z['checked']
 if a.record:
    ix=[j for j in rows if j not in done or (a.retry and done[j]==2)]
    def process(ix):
       nonlocal seq
       secs=int(t+a.cpu-cpu()-2)
       if not ix or secs<7:return
       z=old.measure(d,head,rows,ix,a.limit,secs,code)
       if z['checked']['rc']:
          print('uncredited',code,len(ix),z['checked']['bank'],flush=True)
          if z['checked']['rc']==-9:return
          assert len(ix)>1 and any('alloc'in s for s in z['checked']['bank'])
          ix.sort(key=lambda j:(params[0][j][5],params[0][j][:4]))
          process(ix[:len(ix)//2]);process(ix[len(ix)//2:]);return
       z['checked']['source_sha256']=digest(src);z['ids']=ix
       done.update(check(z,head,rows,src))
       f=HERE/('t%d-%04d.json.gz'%(code,seq));seq+=1
       assert not f.exists()
       f.write_bytes(gzip.compress(json.dumps(z).encode(),mtime=0))
    if a.split:
       for k in range(5):process([j for j in ix if (0 if max(params[0][j][5])==1 else params[0][j][5].index(2)+1)==k])
    else:process(ix)
 missing=[j for j in rows if done.get(j,3)]
 print(code,'open',len(missing),missing[:10],'cpu',cpu()-t,flush=True)
 return missing
def main(d):
 p=argparse.ArgumentParser()
 p.add_argument('codes',type=int,nargs='*')
 p.add_argument('--cpu',type=int,default=250)
 p.add_argument('--limit',type=int,default=50000000)
 p.add_argument('--retry',action='store_true');p.add_argument('--split',action='store_true')
 q=p.add_mutually_exclusive_group();q.add_argument('--summary',action='store_true');q.add_argument('--record',action='store_true')
 a=p.parse_args()
 assert 0<a.limit<2**31-1
 t=cpu();params=start(d);ps=json.loads((HERE/'plans.json').read_text());src=fast.src()
 assert sorted(i//2 for p in ps.values()for i in p['ids'])==list(range(128))
 if not a.summary:old.compile(d,src)
 codes=a.codes or list(map(int,ps))
 pending=[]
 for k in codes:
    if a.record and cpu()-t>a.cpu-7:break
    if run(d,params,ps[str(k)],k,src,a,t):pending.append(k)
 print('cpu',cpu()-t,'open groups',pending,flush=True)
 if not a.record:assert not pending
if __name__=='__main__':
 if not __debug__:raise ValueError()
 with tempfile.TemporaryDirectory()as d:main(Path(d))
