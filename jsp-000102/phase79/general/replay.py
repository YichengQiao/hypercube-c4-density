"""Simultaneous degree and full-square checks for four-site equality cores."""
import json,hashlib,subprocess,tempfile,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
from itertools import combinations,product,permutations
from collections import Counter

F=range(4)
I=[(0,1),(0,2),(1,3),(2,3)]
def types():
 for c in ('0000','0001','0011','0110','0012','0112'):
  A=[(x,1<<d|x) for x in F for d in range(5,8) if int(c[x])+5!=d]
  B=[(x,y) for x,y in I if c[x]!=c[y]]
  C=[(x,1<<d|x) for x in F for d in range(2,5)]
  aut=[]
  for p in permutations(F):
   if all((p[x]^p[y]) in (1,2) for x,y in I) and all((c[x]==c[y])==(c[p[x]]==c[p[y]]) for x,y in product(F,F)):aut.append(p)
  for W in combinations(C,4-len(B)):
   if any(sum(c[x]==i for x,y in W)!=2*c.count(i)-sum(i in(c[x],c[y]) for x,y in I) for i in set(c)):continue
   if any(W>tuple(sorted((p[x],p[x]|1<<q[(x^y).bit_length()-3]) for x,y in W)) for p in aut for q in permutations([2,3,4])):continue
   E=A+B+list(W)
   if any(2*sum((x in s)!=(y in s) for x,y in E)>8*len(s)-2*sum(x in s and y in s for x,y in I) for m in range(1,5) for s in combinations(F,m)):continue
   yield c,E
def masks(E):
 e=lambda x,y: 1<<E.index((x,y)) if(x,y) in E else 0
 yield sum(e(x,y) for x,y in I),0
 for x,y in I:
  for d in range(2,8):
   yield e(x,y)+e(x,x|(1<<d))+e(y,y|(1<<d)),1
 for x in F:
  for a,b in combinations(range(2,8),2):
   yield e(x,x|(1<<a))+e(x,x|(1<<b)),2

edges=I+[(x,1<<d|x) for x in F for d in range(2,8)]
def word(E):return sum(1<<edges.index(e) for e in E)
fs=list(masks(edges))
pc=int.bit_count

def q(n):return (n-5)*(n-6)//2
stars=[word([e for e in edges if x in e]) for x in F]
def need(w,g,t):
 h=g^w; u=g|w; m=w&~g; r=t+pc(m)
 v=1+3*r+sum(q(pc(u&s)) for s in stars)
 for f,k in fs:
  if k<2:
   b=pc(u&f)+1-pc(h&f)%2
   par=9 if k==0 else f&~15
   v-=(b==4)-(b==2 and pc(par&u)!=1)
  else:
   v-=(pc(m&f)==1 and pc(g&w&f)==1)
 return v

def run():
 boards=list(types())
 assert len(boards)==29
 # Verify the color pattern coverage before imposing any boundary condition.
 colors={tuple(map(int,c)) for c,_ in boards}
 seen=set()
 for p in permutations(F):
  if all((p[x]^p[y]) in (1,2) for x,y in I):
   for a in permutations(range(3)):
    for c in colors:
     seen.add(tuple(a[c[x]] for x in p))
 assert len(seen)==81
 data="".join(str(word(E))+"\n" for c,E in boards)
 with tempfile.TemporaryDirectory() as tmp:
  exe=Path(tmp)/'cores'
  subprocess.run(['g++','-std=c++20','-O3','-march=native',str(HERE/'cores.cpp'),'-o',str(exe)],check=True)
  proc=subprocess.run([str(exe)],input=data,text=True,capture_output=True,check=True)
 stages=[list(map(int,line.split())) for line in proc.stderr.splitlines()]
 assert [(i,t) for i,_,t,_ in stages]==list(product(range(29),range(4)))
 rows=[tuple(map(int,s.split())) for s in proc.stdout.splitlines()]
 assert len(set(rows))==len(rows)==1246
 assert Counter((i,t) for i,t,w,g in rows)==Counter({(i,t):n for i,_,t,n in stages if n})
 last=0
 for i,t,w,g in rows:
  c,E=boards[i]
  assert w==word(E) and c=="0000" and w&15==0
  z=w^((1<<28)-16)
  a,b=need(w,g,t),need(z,g,t)
  if a+b>3+t+2*t*(3-t):continue
  assert a==b==4 and t==1 and i==11
  assert all(pc(s&v&~g)==1 for v in (w,z) for s in stars)
  # Count actual possible empty faces avoiding the shared exterior deletion.
  both=sum(1 for f,_ in fs if f&w&~g and f&z&~g)
  assert both<=4 and both+7-3<9
  last+=1
 assert last==144
 return dict(types=len(boards),boards=[dict(color=c,word=word(E),
    passed=[n for j,_,_,n in stages if j==i]) for i,(c,E) in enumerate(boards)],
    passed=len(rows),output_sha256=hashlib.sha256(proc.stdout.encode('ascii')).hexdigest(),
    joint=last,survived=0)

if __name__=='__main__':
 v=run()
 if sys.argv[1:]==['--emit']:print(json.dumps(v,indent=2))
 else:
  assert not sys.argv[1:] and v==json.loads((HERE/'checked.json').read_text())
  print({k:x for k,x in v.items() if k!="boards"})
