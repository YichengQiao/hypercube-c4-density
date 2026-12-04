"""Independent scalar and symmetry checks and radius-zero SAT controls."""
import itertools as it
from shapes import shapes
from model import model,groups,Solver
import json
from pathlib import Path

def scalar():
 s=[(F,Q,Y,p,u)for F in range(4)for Q in range(9)for Y in range(4)
    for p in range(9)for u in(0,1)if Q<=4+6*p and Q+Y+F>=9
    and Q+p+2*Y+2*u<=8 and (Q+p)%2==0]
 assert set(s)=={(2,7,0,1,0),(3,7,0,1,0),(3,5,1,1,0),(3,6,0,2,0),(3,4,2,0,0)}
 for d in range(2,9):
    assert 3*(d<=2)+2*(d<=3)+(d<=4)+(d>=7)+2*(d>=8)==(d-5)*(d-6)//2
    for on in (False,True):
       c=0
       for k in range(2,8):
          a,b=(on,d>k)if k>=4 else (not on,d<=k)
          c+=int(a and b)+int(not(not a and b))
       assert c==6+(2*on-1)*(d-4)
 return [list(q)for q in s]

def geometric():
 def signature(rem,F):return (tuple(sorted(rem[:F])),tuple(rem[F:]))
 seen={2:set(),3:set()}
 for k,eds in shapes():
    for perm in it.permutations([2,4,8,16,32,64],3):
       for swap in (0,1):
          def m(x):
             return (x&1)^swap^sum(v for i,v in enumerate(perm,1)if (x>>i)&1)
          ed=[tuple(sorted(map(m,a)))for a in eds]
          seen[len(k)].add(signature(ed,len(k)))
 expected={2:set(),3:set()}
 for F in (2,3):
    for axes in it.combinations([2,4,8,16,32,64],F):
       triples=[[(0,i),(i,i+1),(1,i+1)]for i in axes]
       for ed in it.product(*triples):
          if F==3:expected[F].add(signature(ed,F));continue
          for x in sum(ed,()):
             for a in range(7):
                u=tuple(sorted((x,x^(1<<a))))
                if u in [(0,1)]+sum(triples,[]):continue
                expected[F].add(signature(ed+(u,),F))
 assert seen==expected
 return [len(seen[i])for i in (2,3)]

def positive():
 ids=[]
 for i,rows in enumerate(groups()):
    c,n=model(rows,0)
    with Solver(name='cadical195',bootstrap_with=c)as s:
       if s.solve():
          m=set(s.get_model())
          assert all(any(x in m for x in clause)for clause in c)
          ids.append(i)
 assert len(ids)==37
 return ids
if __name__=='__main__':
 if not __debug__:raise ValueError
 out=dict(scalar=scalar(),labelled_shapes=geometric(),core_only_sat=positive())
 path=Path(__file__).with_name('controls.json')
 if path.is_file():assert json.loads(path.read_text())==out
 print(json.dumps(out))
