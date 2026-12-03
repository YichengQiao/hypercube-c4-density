from generate import *
def get(d):
 a=json.loads((D/'far11.json').read_text())['checked']
 w=sorted(a['left'])
 if not d:return json.loads((D/'tickets.json').read_text())
 with (d/'near11').open('rb') as f:
  def extract(log):
   lines=log.read_text().splitlines()
   assert lines[0]==a['bank'] and len(lines)==90
   rows=[]
   for l,m in zip(lines[1:-1:2],lines[2:-1:2],strict=True):
    assert l.startswith('OPEN ')and m.startswith('ROW ')
    i=int(m[4:]); f.seek(56*i)
    rows.append([i,list(struct.unpack('<Q12I',f.read(56))),list(map(int,l.split()[1:]))])
   assert sorted({i for i,*_ in rows})==w
   return sorted(rows)
  rows=extract(d/'far11.log'if (d/'far11.log').is_file()else d/'cpu11.log')
  if (d/'cpu11.log').is_file():assert extract(d/'cpu11.log')==rows
 name=D/'tickets.json'
 if '--record'in sys.argv:name.write_text(json.dumps(rows)+'\n')
 assert rows==json.loads(name.read_text())
 return rows
def odd(x):return x+32*(1-x.bit_count()%2)
def physical(F,parity=False):
 E=set()
 for d,u in enumerate(F):
   for x in range(32):
    if u>>x&1:
     a=odd(x) if parity else (x%(1<<d))+((x>>d)<<(d+1))
     E.add(tuple(sorted((a,a^(1<<d)))))
 return E
def matching(E,sites,seed=0):
 adj={}
 for x,y in sorted(E):
    if x not in sites or y not in sites:continue
    if x.bit_count()%2:y,x=x,y
    adj.setdefault(x,[]).append(y)
 m={}
 def take(x):
    for y in adj[x]:
       if y not in seen:
           seen.add(y)
           if y not in m or take(m[y]):
               m[y]=x;return True
    return False
 for x in sorted(adj,key=lambda x:x^seed):
    seen=set();take(x)
 return len(m),sites-set(m)-set(m.values())
def check(r):
 i,g,f=r;U=set(range(64))
 N=[physical(g[1:7]),physical(g[7:])]
 F=[physical(f[1:7],True),physical(f[7:],True)]
 H={x for x in U if not(g[0]>>x&1)}
 assert sum(1<<((x&31)+32*(1-x.bit_count()%2))for x in H)==f[0]
 assert len(H)==51 and all(len(s)==132 for s in F)
 Y=F[0]&F[1]
 def fails(E):
   for seed in [0,63,48,12,22]:
     a,x=matching(F[0]&E[0],U,seed);b,y=matching(F[1]&E[1],U,seed)
     if a+b>43:return True
     V=U-(H&x&y)
     if 43-a-b+len(V)-matching(Y,V)[0]<37:return True
   return False
 if fails(N):return 'initial'
 # Label the join sites of near ordinary axis 4 by base X with bit 4
 # zero and add h at bit 6. All three-site checks use physical endpoints.
 S={a+64*b for b in range(2)for a in U if not a&16}
 selected={a+64*b for b in range(2)for a,y in N[b]if a^y==16}
 assert not selected
 R={(x,x+64)for x in H}
 for b in range(2):R|={(x+64*b,y+64*b)for x,y in N[b]}
 C={(x,y)for x,y in R if x in S and y in S and (x+16,y+16)in R}
 K=set()
 for x in S:
   edge=(x%64,x%64+16)
   N[x//64].add(edge)
   if not fails(N):K.add(x)
   N[x//64].remove(edge)
 a,_=matching(C,K)
 if len(K)-a<38:return len(K)-a
 L={x for x in K if (x%64,x%64+16) in F[x//64]}
 edges=sorted(C)
 near={x:{b if a==x else a for a,b in edges if x in [a,b]}for x in K}
 nodes=0
 def visit(keys,left):
   nonlocal nodes
   nodes+=1
   if len(keys)-matching(C,keys)[0]<left:return False
   p=keys&L
   if not p:return True
   x=min(p,key=lambda x:(len(near[x]&keys),x))
   if visit(keys-{x},left):return True
   e=x%64,x%64+16
   N[x//64].add(e)
   if not fails(N)and visit(keys-near[x]-{x},left-1):return True
   N[x//64].remove(e)
   return False
 r=visit(K,38);print(i,len(K),len(L),nodes,r,flush=True)
 return 40 if r else -nodes
if __name__=='__main__':
 t=cpu();w=time.monotonic();d=Path(sys.argv[1])if len(sys.argv)>1 else None
 rr=get(d)
 from collections import Counter
 a=list(map(check,rr));print(Counter(a),cpu()-t)
 assert all(v=='initial' or v<38 for v in a)
 save('refined',a,t,w)

