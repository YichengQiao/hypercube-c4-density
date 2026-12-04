"""Check attribution and status of the recorded profile-A index 9 cases."""
from split import *
from pathlib import Path
import hashlib
def read(name):
 path=HERE/name
 return json.load(gzip.open(path)if name.endswith('.gz')else path.open())
def checked(name):return read(name)['checked']
def ids(v):
 r={tuple(u[:3]):u[3:]for u in v}
 assert len(r)==len(v)
 return r
def data(kind=9,early=False):
 def checked(name):return read(name.replace('9',str(kind),1)if '9'in name and not name.startswith('bound') else name)['checked']
 dual=read(f'dual{kind}.json.gz');P=dual['splits']
 assert all(([list(a)+[32-h],list(b)+[19+h]]==p)for (h,u,a,b,g),p in zip(modes(kind),P,strict=True))
 tax=lambda i:(32-P[i][0][5],sum(P[i][0][:5]))
 pop=Counter(tax(i)for i in range(len(P)))
 def show(a):return [sum(1 for i,j,s in a if tax(i)==m)for m in pop]
 out={'branches':[list(m)for m in pop],'quota_rows':list(pop.values())}
 A=ids(dual['live']);B=ids(checked('zero9.json.gz')['live'])
 assert B.keys()<=A.keys() and all_values(B,A)
 out['scalar']=show(A)
 out['tight']=show(B)
 high,low={},{}
 for code in (['small']if early else ['small','large']):
    c=checked('exact9-'+code+'.json.gz')
    rows=ids(c['live'])
    feed=[(u,r)for u,r in B.items()if (tax(u[0])==(6,103))==(code=='large')]
    got={}
    for (u,r),w in zip(feed,c['scores'],strict=True):
       s=int(sum(P[u[0]][0])<130);v=r.copy();assert w>=v[s];v[s]=w
       if sum(v)<=43:got[u]=v
    assert got==rows
    high.update(rows)
    l=checked('low9-'+code+'.json.gz')
    feed=[(u,r)for u,r in rows.items()if tax(u[0])in[(5,101),(6,103)]]
    got={}
    for (u,r),w in zip(feed,l['scores'],strict=True):
       assert w>=r[0]
       if w+r[1]<=43:got[u]=[w,r[1]]
    assert got==ids(l['live'])
    low.update(got)
 out['high']=show(high)
 out['second_atlas']=show(low)
 if kind==9:
    f=checked('finish9.json')
    assert len(f['sizes'])==2*out['second_atlas'][1]
    assert sum(v for m,v in f['caps']if m>=38)==len(f['tuples'])
    assert not any(not any(q>u for q,u in zip(a,b))for _,_,a,b in f['tuples'])
    z=checked('join9.json.gz');u=checked('rect9.json')
    assert len(u['calls'])==len(z['live'])==z['hist']['0']and not u['live']and max(u['calls'])<=1000
 elif not early:
    for code in ('small','large'):
       r=checked('pair8-'+code+'.gz')
       assert not r['open']and all(v[-1]==0 for v in r['rows'])
       assert len(r['rows'])==len(checked('low8-'+code+'.json.gz')['live'])
 a=checked('list9-100.gz')['rows'];x=checked('strip9.json.gz');y=checked('check9.json.gz')
 assert {tuple(u[:3])for u in a}=={i for i in high if tax(i[0])==(5,100)}
 assert sorted(i for js,*_ in x['records']for i in js)==list(range(len(a)))
 assert sum(len(x['records'][int(r.split()[0])][0])for r in x['pairs'].splitlines())==y['counts']['total']
 assert not y['live']
 old={i for i in high if tax(i[0])in {(6,101),(6,102),(6,104)}}
 groups=checked('active9.gz')['groups']
 active={}
 for n,p in enumerate(groups):
    for i,j,b,X,Y,v in p['members']:
       k=(i,j,b^int(tax(i)==(6,104)))
       assert k in old and k not in active and X+Y<=43
       active[k]=(n,X,Y,v)
 scores={}
 for path in sorted(HERE.glob(f'bound{kind}-*.gz')):
    c=checked(path.name)
    for i,r,t,z in c['rows']:
       assert i not in scores and groups[i]['low']<=r<=groups[i]['lim']+1
       if t>500000:assert r==groups[i]['low']
       scores[i]=r
 out['active']=show(active)
 out['bound_groups']=len(scores)
 live={k:(n,x,max(y,scores.get(n,0)),v)for k,(n,x,y,v) in active.items()if x+max(y,scores.get(n,0))<=43}
 out['priced']=show(live)
 return out,live
def all_values(v,w):
 return all(x>=u and y>=t for k,(x,y)in v.items()for u,t in [w[k]])
if __name__=='__main__':
 if not __debug__:raise ValueError()
 out,live=data();print(out,len(live))
