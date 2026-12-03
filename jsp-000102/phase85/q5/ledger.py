"""Joint projection of four local prices and all four high-prism axial profiles."""
from margin import *
from functools import lru_cache
Q=(41,41,43,43,51)
def build(d,links=False):
 profile={}
 for s in (d/'prof').read_text().splitlines():
    z=tuple(map(int,s.split()))
    for u,v in [(z[:10:2],z[1:10:2]),(z[1:10:2],z[:10:2])]:
        a=tuple(sorted(zip(u,v)))
        profile[a]=max(profile.get(a,0),z[-1])
 @lru_cache(None)
 def capacity(x,y):
    H=32-x[-1]-y[-1]
    assert H>=4
    cap=[100,101,104,107,108,109,110,111][H-4] if H<=11 else 112
    j=profile.get(tuple(sorted(zip(x,y))),0)
    return min(cap-sum(x[:4])-sum(y[:4]),max(129-sum(x)-sum(y),j))
 layers=[load(d,gap)for gap in range(2)]
 v2=set()
 for t in (d/'c2').read_text().splitlines()[308:]:
    *q,h,n=map(int,t.split());v2.update((*u,h)for u in it.permutations(q))
 book=sorted(set(layers[0][0])|set(layers[1][0])|v2)
 def gap(x):return 68-2*x[4]-sum(x[:4])
 lk={}
 def key(a,b):return tuple(sorted(zip(a[:4],b[:4])))+((a[4],b[4]),)
 if links:
    for j in range(2):
       for line in (d/f'l{j}').read_text().splitlines():
         r=tuple(map(int,line.split()))
         x,y=r[:5],r[5:10]
         for k in [key(x,y),key(y,x)]:lk[k]=max(lk.get(k,0),r[10])
 @lru_cache(None)
 def link(x,y):
    if links and gap(x)+gap(y)<2:return lk[key(x,y)]
    return capacity(x,y)
 by=defaultdict(list)
 for a,b in it.product(book,repeat=2):
    if gap(a)+gap(b)>2:continue
    by[add(a,b)].append((a,b))
 eligible=[];prior=Counter()
 for t,L in by.items():
    y=tuple(v-w for v,w in zip(Q,t))
    for (a,b),(c,e)in it.product(L,by.get(y,[])):
        z=tuple(16-u[4]for u in (a,b,c,e))
        if min(z[0]+z[2],z[1]+z[3])<5:continue
        eps=tuple(gap(u) for u in [a,b,c,e])
        assert sum(eps)==2 and sum(z)==13
        prior[max(eps)]+=1
        ab=link(a,b);ce=link(c,e);ac=link(a,c);be=link(b,e)
        if ab+ce<38 or ac+be<40:continue
        eligible.append((a,b,c,e,z,eps,(ab,ce,ac,be)))
 print('chambers',len(book),'prior',prior,'eligible',Counter(max(v[-2])for v in eligible))
 return capacity,layers,book,eligible
def calc(d):
 s=cpu();capacity,layers,book,eligible=build(d,True)
 def key(a,b):return tuple(sorted(zip(a[:4],b[:4])))+((a[4],b[4]),)
 lk={}
 for i in (2,3):
    for line in (d/f'a{i}').read_text().splitlines():
       r=tuple(map(int,line.split()))
       for x,y in [(r[:5],r[5:10]),(r[5:10],r[:5])]:
          k=key(x,y);lk[k]=max(r[10],lk.get(k,0))
 out=[]
 for *args,z,eps,C in eligible:
    n=tuple(lk[key(args[i],args[j])] if eps[i]+eps[j]==2 else m for (i,j),m in zip(((0,1),(2,3),(0,2),(1,3)),C))
    assert all(x<=y for x,y in zip(n,C))
    if n[0]+n[1]>=38 and n[2]+n[3]>=40:out.append((*args,z,eps,n))
 eligible=out;print('links',len(eligible))
 for gap in range(3):
    dst=d/'cExtra'
    dst.write_bytes(b'\n'.join((d/'c2').read_bytes().splitlines()[:308])+b'\n'+(d/f'p{gap}').read_bytes())
    x=load(d,'Extra')
    if gap<2:assert all(set(m.items())<=set(v.items())for m,v in zip(x,layers[gap]))
    else:layers.append(x)
 tables=defaultdict(Counter);shapes=defaultdict(Counter)
 order=[];rows=[];master=set()
 for k,cell in enumerate(data()):
    row=[]
    for j,y in enumerate(cell):
        q=tuple(w.bit_count()for w in y)
        v={x:32-capacity(x,q)for x in book}
        for layer in layers:
            for a,b in layer[4*k+j].items():
                assert b>=v[a]
                v[a]=b
        row.append(v)
    ok=[]
    for idx,(a,b,c,e,h,eps,C)in enumerate(eligible):
        price=row[0][a]+row[1][b]+row[2][c]+row[3][e]
        tables[max(eps)][price]+=1
        shapes[h,eps][price]+=1
        if price<=43:
          ok.append(idx);master.add(idx)
    order.append(row);rows.append(ok)
 print(cpu()-s,tables,len(shapes),sum(min(x)>43 for x in shapes.values()))
 print('per-far feasible ranges',min(map(len,rows)),max(map(len,rows)),'union',len(master))
 return eligible,order,rows
if __name__=='__main__':calc(Path(sys.argv[1]))
