"""Intersect the allowed two-prism omission bounds over all low-deficit cuts."""
from prices import *
import numpy as np
def load(k,d):
 B,C,U,V,L,G=shape(k,d)
 idx={x:i for i,x in enumerate(B)}
 z=json.load(gzip.open(HERE/f'prices{k}.gz'))
 prices=defaultdict(dict)
 for r in z['prices'].splitlines():
    m=tuple(map(int,r.split()))
    prices[m[:5]][m[5:10]]=32-m[10]
 res=[]
 for w,r in zip(read(k),z['roots'].splitlines(),strict=True):
    m=tuple(map(int,r.split()))
    for u in range(32):
       v=sum((u>>b&1)<<m[5+b]for b in range(5))^m[10]
       for b,i in enumerate(m[5:10]):
          assert w[b]>>slot(u,b)&1==m[i]>>slot(v,i)&1
    q=tuple(t.bit_count()for t in w)
    cost={tuple(q[i]for i in m[5:10]):v for q,v in prices[m[:5]].items()}
    res.append([max(cost.get(x,0),32-U(x,q))for x in B])
 data=np.array(res,np.int16).reshape((-1,5,2,2,len(B)))
 return B,C,U,V,L,G,data
def run(k,d):
 t=local.cpu()
 B,C,U,V,L,G,T=load(k,d)
 n=len(T);idx={x:j for j,x in enumerate(B)}
 pre=Counter();post=Counter();remain=[]
 for j,(a,b)in enumerate(V):
    cuts=G[a,b]
    M=[]
    for q in [a,b]:
       z=[]
       for i in range(5):
          g=72+2*(32-q[-1])-sum(q[:5])+q[i]
          if g>2:continue
          X,Y=[[idx[v]for v in r]for r in zip(*L(q,i))]
          z.append((T[:,i,:,0][:,:,X]+T[:,i,:,1][:,:,Y]).min(axis=-1))
       M.append(np.max(z,axis=0)if z else np.zeros((n,2),np.int16))
    w=M[0]+M[1][:,::-1]
    pre.update(map(int,w.ravel()))
    for i,A in cuts:
       X,Y,Z,W=[[idx[v]for v in r]for r in zip(*A)]
       l=np.maximum(T[:,i,:,0][:,:,X]+T[:,i,:,1][:,:,Y],M[0][:,:,None])
       h=np.maximum(T[:,i,:,0][:,:,Z]+T[:,i,:,1][:,:,W],M[1][:,:,None])
       w=np.maximum(w,(l+h[:,::-1]).min(axis=-1))
    post.update(map(int,w.ravel()))
    for f,s in zip(*np.nonzero(w<=43)):
       remain.append(list(map(int,(j,f,s,M[0][f,s],M[1][f,s^1]))))
 print('scores',pre,post,len(remain),local.cpu()-t)
 f=HERE/f'dual{k}.json.gz'
 z=dict(splits=[[list(a),list(b)]for a,b in V],live=remain,pre=sorted([list(t)for t in pre.items()]),post=sorted([list(t)for t in post.items()]))
 if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(z).encode(),mtime=0))
 else:assert json.load(gzip.open(f))==z
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(int(sys.argv[1]),Path(d))
