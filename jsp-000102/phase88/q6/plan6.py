from prices6 import *
import hashlib,tempfile,subprocess as sp
def plans(d):
 m,b,cs,L=load(d)
 rows=[]
 for i,r in enumerate(gzip.open(HERE/'survived.gz')):
    j,*u=map(int,r.split())
    assert i==j and sorted(set(u))==u
    rows.append(u)
 assert len(rows)==len(cs)==len(L)
 return m,b,cs,L,rows
def choose(plan,i):
 m,b,cs,L,allowed=plan
 c,l=cs[i]
 h=[len(b),*itertools.chain.from_iterable(b),-1]
 h+=[*itertools.chain.from_iterable(c),*l]*5
 idx={q:j for j,q in enumerate(b)}
 r={}
 info=Counter()
 for j in allowed[i]:
    w=m[j]
    q=[k[v]for k,v in zip(L[i],w[:4])]
    slack=43-sum(q)
    assert min(q)>0 and slack>=0
    r[j]=[1,j,*(idx[x]for x in w[:4]),*q,*w[-1]]
    info['maxslack']=max(slack,info['maxslack'])
    info['n']+=1
    info['weight']+=5**slack
    info['gap2']+=int(max(w[5])==2)
 return dict(group=i,**info),h,r
if __name__=='__main__':
 st=prep.cpu()
 with tempfile.TemporaryDirectory()as t:plan=plans(Path(t))
 rows=[choose(plan,i)[0]for i in range(len(plan[2]))]
 for v in sorted(rows,key=lambda x:x['weight']):print(v)
 f=HERE/'stats.json'
 if '--record'in sys.argv:f.write_text(json.dumps(rows,indent=1)+'\n')
 else:assert rows==json.loads(f.read_text())
 print('cpu',prep.cpu()-st)
