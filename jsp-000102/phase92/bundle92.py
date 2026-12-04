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
sys.path.insert(0,str(D.parent/"phase89"))
import bundle89
sys.path.insert(0,str(D.parent/"phase90"))
import bundle90
sys.path.insert(0,str(D.parent/"phase91"))
import bundle91
MAIN=['pure5/Tournament92', 'pure5/Square92', 'Price92', 'Path92', 'Three92', 'Pop92', 'Pure92', 'Tight92', 'Fee92', 'Nil92', 'Cases92', 'Flat92', 'five17/Arms92', 'five17/ArmsData92']
MORE=[]
SHOW=['Tournament92.bound', 'Tournament92.lower', 'Tournament92.five', 'Tournament92.fiveOne', 'Tournament92.middle', 'Square92.no', 'Square92.three', 'Price92.rows', 'Price92.budget', 'Path92.joined', 'Path92.price', 'Three92.impossible', 'Pop92.tight', 'Pure92.five', 'Tight92.exactCost', 'Fee92.row', 'Fee92.cap', 'Nil92.ledger', 'Cases92.classify', 'Cases92.upper', 'Flat92.heavy', 'Flat92.signature', 'Flat92.each', 'Arms92.pack', 'ArmsData92.valid', 'ArmsData92.terminals']
def assemble():
    files={Path(n).stem:root/(n+'.lean')
          for root,ls in [(D.parent/'phase75',standalone.old),(build76.D,build76.MAIN+['next/Sectors76']),
                          (bundle77.D,bundle77.MAIN+bundle77.MORE),(bundle78.D,bundle78.MAIN+bundle78.MORE),(bundle79.D,bundle79.MAIN+bundle79.MORE),(bundle80.D,bundle80.MAIN+bundle80.MORE),(bundle81.D,bundle81.MAIN+bundle81.MORE),(bundle82.D,bundle82.MAIN+bundle82.MORE),(bundle83.D,bundle83.MAIN+bundle83.MORE),(bundle84.D,bundle84.MAIN+bundle84.MORE),(bundle85.D,bundle85.MAIN+bundle85.MORE),(bundle86.D,bundle86.MAIN+bundle86.MORE),(bundle87.D,bundle87.MAIN+bundle87.MORE),(bundle88.D,bundle88.MAIN+bundle88.MORE),(bundle89.D,bundle89.MAIN+bundle89.MORE),(bundle90.D,bundle90.MAIN+bundle90.MORE),(bundle91.D,bundle91.MAIN+bundle91.MORE),(D,MAIN)] for n in ls}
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
