"""Emit a fully checked map into the explicit canonical chart."""
from pathlib import Path
import sys,re
P=Path(__file__).resolve().parent
B=P.parents[1]/'phase57'
sys.path[:0]=[str(B),str(B/'spins')]
from physical import ep,readrow
from canonical_key import key

def txt():
    words,(origin,axes)=key([ep(e) for e in readrow(491)])
    mv=lambda x:sum((((x^origin)>>a)&1)<<b for b,a in enumerate(axes))
    packed=hex(sum(mv(v)<<(8*v) for v in range(256)))
    torig=[axes.index(i) for i in range(8)]
    formula='+'.join(f'(((a >>> {i}) &&& 1)*{1<<j})' for j,i in enumerate(axes))
    src=(B/'physical/Chart401.lean').read_text(encoding='utf8')
    src=src[:src.index('-- A vertex')]+f"""
def permAxis (i : Nat) := {torig}[i]?.getD 8
def mvFormula (v : Nat) := let a := v ^^^ {origin}
  {formula}
def mv (v : Nat) := ({packed} >>> (8*v)) &&& 255
"""+src[src.index('theorem mv_formula'):]
    src=re.sub(r'def canonicalWords := .*','def canonicalWords := '+str(list(words)),src)
    src=src.replace('Excludes401','Excludes491').replace('Row401','Row491')
    return src
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    q=P/'Chart491.lean'
    if '--record' in sys.argv:q.write_bytes(txt().encode())
    assert q.read_bytes()==txt().encode()

