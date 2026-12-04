"""Pure Lean build for the physical facet alignment and depth theorems."""
from pathlib import Path
import sys,re,hashlib
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase77'))
import bundle77
from bundle77 import build76, standalone
sys.path.insert(0,str(D.parent/'phase78'))
import bundle78
sys.path.insert(0,str(D.parent/'phase79'))
import bundle79
sys.path.insert(0,str(D.parent/'phase80'))
import bundle80
sys.path.insert(0,str(D.parent/'phase81'))
import bundle81
sys.path.insert(0,str(D.parent/'phase82'))
import bundle82
sys.path.insert(0,str(D.parent/'phase83'))
import bundle83
sys.path.insert(0,str(D.parent/'phase84'))
import bundle84
sys.path.insert(0,str(D.parent/'phase85'))
import bundle85
sys.path.insert(0,str(D.parent/'phase86'))
import bundle86
sys.path.insert(0,str(D.parent/'phase87'))
import bundle87
sys.path.insert(0,str(D.parent/"phase88"))
import bundle88
MAIN=['Roots89', 'Facet89', 'nine/Flat89', 'eleven/Eleven89', 'optimal/Payer89', 'six/PairPay89', 'Links89', 'Nine89', 'Triple89', 'Least89', 'Trim89', 'Stable89', 'Six89', 'Sweep89', 'Word89']
MORE=['single11/Single89', 'Excess89']
SHOW=['Facet89.eight', 'Facet89.nine', 'Facet89.forbidden', 'Facet89.alternatives', 'Facet89.even', 'Flat89.regularFaces', 'Flat89.transfer', 'Flat89.nested', 'Flat89.regular', 'Eleven89.transfer', 'Eleven89.redPair', 'Payer89.square_cost', 'Payer89.motifs', 'Payer89.crossing', 'Payer89.seed', 'PairPay89.triple', 'PairPay89.thresholds', 'Links89.incident', 'Links89.zero', 'Links89.parallel', 'Links89.cross', 'Nine89.excluded', 'Nine89.eleven', 'Nine89.square', 'Nine89.cover', 'Nine89.shorter', 'Triple89.dependency', 'Triple89.pivot', 'Triple89.narrow', 'Least89.thirteen', 'Least89.first', 'Least89.square', 'Least89.upper', 'Least89.remaining', 'Trim89.trim', 'Stable89.restore', 'Stable89.bound', 'Six89.allowed', 'Sweep89.saturated', 'Word89.forbidden']
def assemble():
    files={Path(n).stem:root/(n+'.lean')
          for root,ls in [(D.parent/'phase75',standalone.old),(build76.D,build76.MAIN+['next/Sectors76']),
                          (bundle77.D,bundle77.MAIN+bundle77.MORE),(bundle78.D,bundle78.MAIN+bundle78.MORE),(bundle79.D,bundle79.MAIN+bundle79.MORE),(bundle80.D,bundle80.MAIN+bundle80.MORE),(bundle81.D,bundle81.MAIN+bundle81.MORE),(bundle82.D,bundle82.MAIN+bundle82.MORE),(bundle83.D,bundle83.MAIN+bundle83.MORE),(bundle84.D,bundle84.MAIN+bundle84.MORE),(bundle85.D,bundle85.MAIN+bundle85.MORE),(bundle86.D,bundle86.MAIN+bundle86.MORE),(bundle87.D,bundle87.MAIN+bundle87.MORE),(bundle88.D,bundle88.MAIN+bundle88.MORE),(D,MAIN)] for n in ls}
    out=['import Std\n-- Parity and the cost of a chosen direction in the eight-cube.\n']
    seen={'Std'}
    def visit(k):
        if k in seen:return
        p=files[k]
        lines=[]
        for s in p.read_text(encoding='utf8').splitlines():
            if s.startswith('import '):visit(s[7:])
            elif not s.startswith(('#print axioms ', '-- Finite physical input.')):lines.append(s)
        out.append('\n-- '+p.relative_to(D.parent).as_posix()+'\nsection\n'+'\n'.join(lines)+'\nend\n')
        seen.add(k)
    for name in MAIN:visit(Path(name).stem)
    text=''.join(out)+'\n'+''.join('#print axioms '+n+'\n'for n in SHOW)
    assert not re.search(r'\b(?:axiom|sorry|admit|native_decide|ofReduceBool|unsafe)\b',text)
    return text.encode('utf-8')
if __name__=='__main__':
    b=assemble()
    p=D/'Standalone.lean'
    if '--record'in sys.argv:p.write_bytes(b)
    assert p.read_bytes()==b
    print(len(b),hashlib.sha256(b).hexdigest())
