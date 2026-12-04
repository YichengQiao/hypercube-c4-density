"""Use the 215 radius-six labels from the parent opposite catalogue."""
from pathlib import Path
import sys
T=Path(__file__).resolve().parent
sys.path[:0]=[str(T.parent/'six7'),str(T.parents[1]/'phase88/q4')]
import groups,search,tight
from search import *
from types import SimpleNamespace
import argparse
def setup():
 G=groups.generate(2)
 F=[x for v in G.values()for x in v]
 assert all([(g>>(64*i)&(2**64-1)).bit_count()for i in range(7)]==[47,45,45,43,43,41,37]for g in F)
 prep.Q[2]=(40,42,42,44,51)
 prep.words=lambda k:F
 return G,F
def preis(d,F):
 t=cpu()
 pre=get(d,2)
 active,z=sieve.trial(d,2,pre)
 out=dict(labels=F,pre=pre,active=active.decode(),stats=z)
 path=T/'input.gz'
 if '--record' in sys.argv:
    assert not path.exists()
    path.write_bytes(gzip.compress(json.dumps(dict(checked=out,cpu=cpu()-t)).encode(),mtime=0))
 else:assert json.load(gzip.open(path))['checked']==out
 print('cpu',cpu()-t)
if __name__=='__main__':
 if not __debug__:raise ValueError
 G,F=setup()
 with tempfile.TemporaryDirectory()as d:preis(Path(d),F)
