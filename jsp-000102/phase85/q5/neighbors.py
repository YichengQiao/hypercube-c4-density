"""All one-for-one exchanges from remaining q5 facets to either closed facet."""
from local import *
def graph():
 S=[]
 for r,z in json.load(gzip.open(D.parents[1]/'phase84/spectrum/exact.json.gz'))['5']:
    for m in z:S.append(sum(w<<(64*i)for i,w in enumerate([a|b<<32 for a,b in zip(r[:6],r[6:])]+[m])))
 return S
def blades(banned=(69,70)):
 S=graph();out=[]
 for i,j in it.product(range(2),repeat=2):
    p=[0,1,2+i,3-i,4+j,5-j,6]
    mv=[sum(1<<p[d]for d in range(7)if x>>d&1)for x in range(128)]
    for x in range(128):
       for o in banned:
          w=S[o];g=0
          for t in range(448):
             if not w>>t&1:continue
             d=t//64;y=t%64;a=p[d];y=mv[y+((y>>d)<<d)]^x
             g|=1<<(64*a+(y%2**a)+((y>>(a+1))<<a))
          for l,F in enumerate(S):
             if l in banned or (g&~F).bit_count()!=1:continue
             r=(g&~F).bit_length()-1
             d=r//64;y=r%64;v=y+((y>>d)<<d)
             out.append([l,o,i,j,x,d,v,v+(1<<d)])
 return out
if __name__=='__main__':
 S=graph()
 for i in (51,52):
    assert S[i]^(S[i+18])==3072
    assert S[i]%(1<<64)==13687982909391632061 and S[i+18]%(1<<64)==13687982909391633085
 ans=blades();print(ans)
 assert ans==[[51,69,0,0,0,0,22,23],[52,70,0,0,0,0,22,23]]
 assert not blades((69,70,51,52))
