"""A conservative common loss even when no original equals the common chamber."""
from cross import *
def source():
 s=focus.source().decode()
 def rep(a,b):
    nonlocal s
    assert s.count(a)==1,a
    s=s.replace(a,b)
 rep('int cap[4][256]={};','int cap[4][256]={},base[4][256]={};')
 rep('int &b=cap[i][t.n[i]];','''int &p=base[i][t.n[i]]; assert(t.L[i]>0);
      if(p)assert(p==t.L[i]);else p=t.L[i];
      int &b=cap[i][t.n[i]];''')
 rep('bank[i][j].push_back({x,mask,score,(unsigned short)i});',
     '''if(score<base[i][j]){score=base[i][j];mask=0;}
           if(score>cap[i][j])continue;
           bank[i][j].push_back({x,mask,score,(unsigned short)i});''')
 return s.encode()
def component(F):
 seen=set()
 for i in range(len(F)//2):
    if i in seen:continue
    J=[i];seen.add(i)
    for j in J:
       for k in range(len(F)//2):
          if k not in seen and (F[2*j]^F[2*k]).bit_count()==2:J.append(k);seen.add(k)
    yield sorted(J)
def start(d,kind=1,pre=None,P=None):
 pre=json.load(gzip.open(HERE/'prices.json.gz'))if pre is None else pre
 m,b,cs,L=data(d,kind,pre)
 P=unpack(gzip.decompress((HERE/'coupled.gz').read_bytes()))if P is None else P
 F=words(kind)
 return m,b,cs,L,P,F
def prepare_input(params,ids):
 m,b,cs,L,P,F=params
 assert 1<=len(ids)<=4
 ix=sorted(set().union(*(set(P[i])for i in ids)))
 common=old.chart(old.reduce(old.and_,(F[i]for i in ids)))
 head=[len(b),*it.chain.from_iterable(b),-1]
 for c,l in (common,*(cs[i]for i in ids+[ids[0]]*(4-len(ids)))):
    head.extend(it.chain.from_iterable(c));head.extend(l)
 index={q:i for i,q in enumerate(b)}
 rows={}
 for j in ix:
    avail=[i for i in ids if j in P[i]]
    q=m[j][:4]
    low=[min(L[i][k][v]for i in ids) for k,v in enumerate(q)]
    x,y=[max(P[i][j][a]for i in avail) for a in (0,1)]
    allow=sum(1<<u for u,i in enumerate(ids) if i in avail)
    assert x<=m[j][6][2] and y<=m[j][6][3] and x+y>=40
    rows[j]=[allow,j,*(index[u]for u in q),*low,*m[j][6][:2],x,y]
 return head,rows
def plans(params):
 from math import comb
 m,b,cs,L,P,F=params
 out={}
 for ids in component(F):
    plans=[]
    for a in (0,1):
       idx=[2*i+a for i in ids]
       _,rows=prepare_input(params,idx)
       c=Counter((max(m[j][5]),43-sum(u[6:10]))for j,u in rows.items())
       estimates=[sum(comb(t+4,4)*n for (g,t),n in c.items()if g==i)for i in [1,2]]
       plans.append(dict(ids=idx,arrays=len(rows),costs=estimates,slack=max(t for g,t in c)))
    out[str(ids[0])]=min(plans,key=lambda x:sum(x['costs'])+x['costs'][1])
 return dict(sorted(out.items(),key=lambda z:sum(z[1]['costs'])+z[1]['costs'][1]))
def main(d):
 t=cpu()
 z=plans(start(d))
 f=HERE/'plans.json'
 if '--record'in sys.argv:f.write_text(json.dumps(z,indent=1)+'\n')
 else:assert z==json.loads(f.read_text())
 print(len(z),sum(len(x['ids'])for x in z.values()),sum(x['arrays']for x in z.values()),list(z.items())[:6],cpu()-t)
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:main(Path(d))
