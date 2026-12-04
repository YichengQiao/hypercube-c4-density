"""Choose one low-prism cut using the scalar allowances of both sides."""
from deep import *
def choices(k,d,allcuts=False):
 B,C,U,V,L,G,T=load(k,d)
 r=json.load(gzip.open(HERE/f'prices{k}.gz'))['roots'].splitlines()
 data=defaultdict(dict)
 for line in json.load(gzip.open(HERE/f'deep{k}.gz'))['checked']['data'].splitlines():
    row=tuple(map(int,line.split()))
    data[row[:5]][row[5:10]]=32-row[-1]
 ix={q:i for i,q in enumerate(B)}
 for j,line in enumerate(r):
    w=tuple(map(int,line.split()))
    for key,v in data[w[:5]].items():
       q=tuple(key[a]for a in w[5:10])
       a=T[j//20,j//4%5,j//2%2,j%2]
       a[ix[q]]=max(v,a[ix[q]])
 F=physical(k)
 groups=defaultdict(list)
 pres=json.load(gzip.open(HERE/f'estimate{k}.json.gz'))['checked']['n']
 for pos,(i,j,b,x,y)in enumerate(cases(k)):
    side=int(sum(V[i][0])>=130)
    q=V[i][side]
    key=(q,tuple(split(F[j],side^b)))
    groups[key].append((i,j,b^side,x if side else y,y if side else x,pres[pos]))
 print('groups',len(groups),flush=True)
 ans=[]
 for (q,w),rows in groups.items():
    _,j,b,_,_,_=rows[0]
    lim=43-min(row[3]for row in rows)
    opts=[];low=min(row[4]for row in rows)
    for p in range(5):
       g=q[p]+136-2*q[-1]-sum(q[:5])
       if g>2:continue
       t0,t1=T[j,p,b,:]
       pairs=[[ix[x],ix[y],int(t0[ix[x]]),int(t1[ix[y]])]for x,y in L(q,p)if t0[ix[x]]+t1[ix[y]]<=lim]
       if not pairs:break
       m=min(c+d for x,y,c,d in pairs)
       low=max(low,m)
       cost=sum((lim-c-d+1)**4 *(1+12*(max(gap(B[x]),gap(B[y]))==2))for x,y,c,d in pairs)
       opts.append((cost,p,pairs))
    else:
       rows=[[i,j,b,x,max(low,y),n]for i,j,b,x,y,n in rows if x+low<=43]
       if rows:
          a,p,pairs=min(opts)
          ans.append(dict(q=list(q),far=list(w),lim=lim,low=low,members=rows,cost=a,p=p,pairs=pairs))
          if allcuts:ans[-1]['choices']=sorted(opts)
 return B,ans
def run(k,d):
 t=local.cpu()
 B,ans=choices(k,d)
 counts=Counter((sum(u['q'][:5]),u['q'][u['p']]+136-2*u['q'][-1]-sum(u['q'][:5]))for u in ans)
 print(len(ans),sum(len(u['members'])for u in ans),sum(r[-1]for u in ans for r in u['members']),counts,local.cpu()-t)
 check=dict(book=list(map(list,B)),groups=ans)
 file=HERE/f'active{k}.gz'
 if '--record'in sys.argv:file.write_bytes(gzip.compress(json.dumps(dict(checked=check,cpu=local.cpu()-t)).encode(),mtime=0))
 else:assert json.load(gzip.open(file))['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(int(sys.argv[1]),Path(d))
