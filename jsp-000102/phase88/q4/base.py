"""A single marked reading, with cuts of 38 and 40."""
from pathlib import Path
import sys
HERE4=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE4.parents[1]/'phase87/q1'))
import prep,sieve,engine
from prep import *
prep.Q[4]=(41,41,42,44,51)
raw=prep.words
def physical(kind=4):
 assert kind==4
 F=raw(kind)[::2]
 assert len(F)==184
 assert all([(g>>(64*i)&(2**64-1)).bit_count()for i in range(7)]==[47,45,44,44,43,41,37]for g in F)
 return F
prep.words=physical
def clusters(F,dist=2):
 seen=set()
 for i in range(len(F)):
    if i in seen:continue
    J=[i];seen.add(i)
    for j in J:
       for k in range(len(F)):
          if k not in seen and (F[j]^F[k]).bit_count()<=dist:J.append(k);seen.add(k)
    yield sorted(J)
def main(d):
 t=cpu()
 p=HERE4/'prices.json.gz'
 if '--sieve'not in sys.argv:
    x=get(d,4)
    if '--record'in sys.argv:p.write_bytes(gzip.compress(json.dumps(x).encode(),mtime=0))
    else:assert x==json.load(gzip.open(p))
    print('price generation',cpu()-t,flush=True)
 if '--pre'not in sys.argv:
    t=cpu()
    a,z=sieve.trial(d,4,json.load(gzip.open(p)))
    f=HERE4/'survived.gz';g=HERE4/'sieve.json'
    r=dict(checked=z,cpu=cpu()-t)
    if '--record'in sys.argv:
       f.write_bytes(gzip.compress(a,mtime=0));g.write_text(json.dumps(r)+'\n')
    else:assert gzip.decompress(f.read_bytes())==a and z==json.loads(g.read_text())['checked']
    print('sieve cpu',r['cpu'])
if __name__=='__main__':
 if not __debug__:raise ValueError()
 with tempfile.TemporaryDirectory()as d:main(Path(d))
