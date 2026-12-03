"""Pure Lean build for the physical two- and three-cut theorems."""
from pathlib import Path
import sys,re,hashlib
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase77'))
import bundle77
from bundle77 import build76, standalone
MAIN=['glue/'+n+'78' for n in 'Shared Integrate Uniform Stitch Loss Distance PairBase Parity Pair Profile'.split()]
MAIN+='Common78 Join78 Orbit78 Price78 Boundary78 Shrink78 Unique78 Fiber78 Six78 Twin78 Refine78 BaseTri78 Triple78'.split()
MORE=['search/Corner78','facet/Facet78','Pack78','Data78','Witness78','triangle/Gauge78','Threshold78']
SHOW='Unique78.close Unique78.unique Twin78.stitch Twin78.pair Twin78.light Triple78.three'.split()
def assemble():
    files={Path(n).stem:root/(n+'.lean')
          for root,ls in [(D.parent/'phase75',standalone.old),(build76.D,build76.MAIN+['next/Sectors76']),
                          (bundle77.D,bundle77.MAIN+bundle77.MORE),(D,MAIN)] for n in ls}
    out=['import Std\n-- Two and three coordinate cuts of the eight-cube.\n']
    seen={'Std'}
    def visit(k):
        if k in seen:return
        p=files[k]
        lines=[]
        for s in p.read_text(encoding='utf8').splitlines():
            if s.startswith('import '):visit(s[7:])
            elif not s.startswith('#print axioms '):lines.append(s)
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
