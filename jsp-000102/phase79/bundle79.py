"""Pure Lean build for the physical two- and three-cut theorems."""
from pathlib import Path
import sys,re,hashlib
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase77'))
import bundle77
from bundle77 import build76, standalone
sys.path.insert(0,str(D.parent/'phase78'))
import bundle78
MAIN=['Cut79']+['gauge/'+n+'79' for n in 'Pivot Zero One Large LargeChoice'.split()]
MAIN+=[n+'79' for n in 'Inside Charge Budget Positive Threshold Tight Slice Pay Pair Envelope Fine Slot Rigidity Columns Square Shade Light Empty Sum Totals'.split()]
MORE=['Sharp79','facet/Facet79','facet/Triple79','lights/Lights79']
SHOW='Envelope79.triple Envelope79.two Threshold79.half Threshold79.thirty Zero79.stronger Tight79.equality Fine79.localRule Rigidity79.forced Light79.profile Totals79.generic Totals79.evenOne Totals79.light Totals79.profileA'.split()
def assemble():
    files={Path(n).stem:root/(n+'.lean')
          for root,ls in [(D.parent/'phase75',standalone.old),(build76.D,build76.MAIN+['next/Sectors76']),
                          (bundle77.D,bundle77.MAIN+bundle77.MORE),(bundle78.D,bundle78.MAIN+bundle78.MORE),(D,MAIN)] for n in ls}
    out=['import Std\n-- Two and three coordinate cuts of the eight-cube.\n']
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
