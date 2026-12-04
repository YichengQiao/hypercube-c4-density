"""Prepare the original (not intersected) price and link ledgers."""
import groups,parts
from rare import *
P=groups.P
def setup(d):
 roots=parts.parts(7,3)
 F=[];A=[]
 for i,q,j,V in roots:
    for n in range(0,len(V),4):
       w=V[n:n+4];A.append(list(range(len(F),len(F)+len(w))));F.extend(w)
 assert len(F)==len(set(F))==384 and len(A)==147
 assert all([(g>>(64*i)&(2**64-1)).bit_count()for i in range(7)]==[47,45,43,43,43,43,37]for g in F)
 prep.Q[7]=(42,42,42,42,51)
 prep.words=lambda l:F
 return F,A
def save(f,z,t):
 print(f,cpu()-t,flush=True)
 if '--record'in sys.argv:
    (P/f).write_bytes(gzip.compress(json.dumps(dict(checked=z,cpu=cpu()-t)).encode(),mtime=0))
 else:assert json.load(gzip.open(P/f))['checked']==z
def read(f):return json.load(gzip.open(P/f))['checked']
def main(d):
 t=cpu()
 F,A=setup(d)
 pre=get(d,7)
 save("pre.gz",dict(groups=A,far=F,pre=pre),t)
if __name__=='__main__':
 if not __debug__:raise ValueError
 with tempfile.TemporaryDirectory()as d:main(Path(d))
