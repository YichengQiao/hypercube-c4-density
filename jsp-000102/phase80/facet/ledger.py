"""Check recorded mass, both sets of counts and optional per-board agreement."""
from generate import *
def check(d=None):
 def read(s):return json.loads((D/(s+'.json')).read_text())['checked']
 a=read('near')
 atlas=json.load(gzip.open(J/'phase64/census/atlas132.json.gz'))['graphs']
 count={}
 for r in atlas:
    p=set(itertools.permutations(x.bit_count() for x in r[:6]))
    assert r[6]%len(p)==0
    for v in p:count[v]=count.get(v,0)+r[6]//len(p)
 q=sorted(set(tuple(sorted(85-x-y for x,y in zip(u,v))) for u in count for v in count))
 possible=[list(v[2:])+[38,38]for v in q if min(v)==38 and v.count(38)>=2]
 assert sorted(possible)==sorted(a['q']) and len(possible)==8
 lines=a['text'].splitlines();assert lines[:3]==['2 66 37440','3 72 49920','4 17 6336'] and len(lines)==12
 rows=[]
 for i,h in enumerate(a['q']):
    x,y=[list(map(int,v.split())) for v in lines[i+4].split(':')]
    assert x[0]==i and x[1]==sum(x[2:]) and y[1]==sum(y[2:]) and y[0]<=min(y[1],x[1])
    if i==7:
       assert x[1]==y[1]==0 and a['sha'][7]==hashlib.sha256(b'').hexdigest()
       continue
    r,s=read(f'far{i}'),read(f'cpu{i}')
    m=sum(c for k,c in count.items() if tuple(85-a-b for a,b in zip(h,k))in count)
    assert m==int(r['bank'].split()[-1]) and r['bank']==s['bank']
    assert r['n']==s['n']==y[1] and r['totals'][0]==2*y[1]*m
    sem=lambda row:[row[j] for j in (0,2,3,5,6,7,8,9)]
    assert sem(r['totals'])==sem(s['totals'])
    assert r['left']==s['left']==[] and r['totals'][-1]==0
    if d:
       f=d/f'far{i}';g=d/f'cpu{i}'
       assert sha(f)==r['sha'] and sha(g)==s['sha'] and sha(d/f'near{i}')==a['sha'][i]
       with f.open()as u,g.open()as v:
           for line1,line2 in zip(u,v,strict=True):
              x1=line1.split();x2=line2.split()
              assert x1[0]==x2[0] and sem(x1[1:])==sem(x2[1:])
    rows.append([x[1],*y[:2],m,*r['totals'][-3:]])
 from deficit import quotas
 v=quotas();assert [z for z in v if z[0]<=40]==v[:3]
 m=read('multi6');ds=[read('def0'),m['rows']['1'],m['rows']['2']]
 counts=[ds[0]['text'].splitlines()[-1]]+[' '.join(z.split()[1:])for z in m['text'].splitlines()[-2:]]
 extra=[]
 for k,x in enumerate(ds):
    assert x['q']==v[k]
    a,b,c=map(int,counts[k].split(':')[0].split())
    assert b<=min(a,c) and c==sum(map(int,counts[k].split(':')[1].split()))
    ix=10+k
    y=read(f'far{ix}')
    assert y['n']==c and y['totals'][-1]==(44 if k==1 else 0)
    mass=sum(t for col,t in count.items() if tuple(85-u-w for u,w in zip(v[k],col))in count)
    assert int(y['bank'].split()[-1])==mass and y['totals'][0]==2*c*mass
    if ix==12:
       assert read('sample12')['source']==y['sha']
    if ix in (10,11,12):
       z=read(f'cpu{ix}')
       assert sem(z['totals'])==sem(y['totals']) and z['n']==c and z['left']==y['left']
       if d:
          f=d/f'far{ix}';g=d/f'cpu{ix}'
          assert sha(f)==y['sha'] and sha(g)==z['sha'] and sha(d/f'near{ix}')==x['sha']
          with f.open()as r,g.open()as t:
             for x1,x2 in zip(r,t,strict=True):
                 assert sem(x1.split()[1:])==sem(x2.split()[1:])
    extra.append([a,b,c,mass,*y['totals'][-3:]])
 assert len(read('refined'))==44 and all(i<38 for i in read('refined'))
 for i,n,c in read('physical0')+read('physical11'):
    assert 0<=c<=n and (n==0 if i==7 else n==read(f'far{i}')['n'])
 pending=[list(p)for p in q if p.count(38)==1 and p[0]==38 and (p[1]>39 or p[2]>40)]
 assert len(pending)==13
 return dict(rows=rows,sums=list(map(sum,zip(*rows))),extra=extra,extra_sums=list(map(sum,zip(*extra))),pending=pending)
if __name__=='__main__':
 t=cpu();w=time.monotonic()
 r=check(Path(sys.argv[1])if len(sys.argv)>1 else None)
 print(r);save('ledger',r,t,w)

