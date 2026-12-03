from edgeopts import *
def valid(j,k,A,B,W):
  U,S,a,_=A; V,T,b,_=B
  if len(S^T)>6:return False
  for x,y,l in [(S,T,6),(S^P,T^P,7)]:
    F=x|y;E=links(F)
    Q=sum((u^v)in (1<<j,1<<k,1<<l)for u,v in combinations(F,2))
    if 5*len(F)-2*E+Q>17 or 7*len(F)-2*E>32 or len(F)-E+Q>2:return False
  def tie(l):
    return len({slot(x,l)for x in U if (x^1<<l)not in S|P}
              &{slot(x,l)for x in V if (x^1<<l)not in T|P})
  return a+b<=sum(n+(min(n,tie(l))if l not in (j,k)and n else 0)
        for l,(n,c,d)in enumerate(W))
def sets(W):
    R=[list(check(W,k))for k in range(5)]
    if any(not x for x in R):return
    def go(j,A):
        if j==5:yield A;return
        for t in R[j]:
            if all(valid(j,k,t,u,W)for k,u in enumerate(A)):
                yield from go(j+1,[*A,t])
    yield from go(0,[])
if __name__=='__main__':
 from double import forms,test
 import json,time,resource
 if not __debug__:raise RuntimeError('requires assertions')
 start=time.process_time()
 F=forms(4)+forms(5)
 assert len(F)==22 and not any(list(test(B,4))for B in F)
 rows=list(anchors())
 assert len(rows)==36 and not any(list(sets(W))for W in rows)
 print(json.dumps(dict(empty_shapes=len(F),two_anchors=len(rows),survivors=0,
   cpu_s=time.process_time()-start,peak_process_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)))
