"""Assemble and audit the single Lean file for the sharp two-deletion theorem."""
import sys,re,hashlib
from pathlib import Path
from prev76 import MAIN
D=Path(__file__).resolve().parent
P=D.parent/'phase75'
old='Core75 Fold75 Degree75 Balance75 Bound75 Gauge75 Witness75 Repair75 Exact75 Sites75 Deletion75 construct/Arm75'.split()
def assemble():
    order=[P/(s+'.lean')for s in old]+[D/(s+'.lean')for s in MAIN]
    seen={'Std'}
    text='import Std\n\n-- Sharp76.sharp. Source-only build with Lean 4.19.0.\n'
    for f in order:
        src=f.read_text(encoding='utf-8')
        ls=[]
        for s in src.splitlines():
            if s.startswith('import '):
                assert s[7:]in seen,s
            elif not s.startswith('#print axioms'):ls.append(s)
        seen.add(f.stem)
        text+='\n-- '+f.relative_to(P.parent).as_posix()+'\nsection\n'+'\n'.join(ls)+'\nend\n'
    text+='\n#print axioms Sharp76.threeDeletions\n#print axioms Sharp76.sharp\n'
    assert not re.search(r'\b(?:axiom|sorry|admit|native_decide|ofReduceBool|unsafe)\b',text)
    return text.encode('utf-8')
if __name__=='__main__':
    raw=assemble()
    f=D/'Standalone.lean'
    if '--record'in sys.argv:f.write_bytes(raw)
    assert f.read_bytes()==raw
    print('Std only,',len(raw),'bytes, SHA-256',hashlib.sha256(raw).hexdigest())
