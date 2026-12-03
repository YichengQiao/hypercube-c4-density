"""Build the full physical inputs to the group alignment theorem."""
from pathlib import Path
import json,gzip,sys
D=Path(__file__).resolve().parent
F=[]
src=D.parent/'phase84/spectrum/exact.json.gz'
for row,heavy in json.load(gzip.open(src))['5']:
    for mark in heavy:
        out=0
        for i in range(7):
            for k in range(64):
                word=mark if i==6 else row[i+6*(k//32)]
                b=k if i==6 else k%32
                if word>>b&1: out|=1<<(64*i+k)
        assert out.bit_count()==301
        F.append(out)
assert len(F)==77
C=[r['component']for r in json.load(gzip.open(D.parent/'phase85/components.json.gz'))['checked']['components']]
# Include the previous component too.
C.append([51,52,69,70])
assert sorted(i for g in C for i in g)==list(range(77))
def emit(g):
    base=F[g[0]]
    for i in g:base&=F[i]
    return '  ('+str(base)+', ['+',\n     '.join('('+str(i)+', '+str(F[i])+')'for i in g)+'])'
s='''import Std
namespace Masks86
abbrev Group := Nat × List (Nat × Nat)
def mask (c : Fin 4) := '''+str(sum(1<<(128+4*k)for k in range(80)))+''' <<< c.val
def groups : List Group := [
'''+',\n'.join(map(emit,C))+']\nend Masks86\n'
p=D/'Masks86.lean'
if '--record'in sys.argv:p.write_bytes(s.encode())
assert p.read_bytes()==s.encode()
print(len(C),len(F),len(s))
