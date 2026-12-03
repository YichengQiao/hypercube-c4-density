"""Monolithic Std-only proof and modular build order."""
from pathlib import Path
import sys,re,hashlib
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase76'))
import standalone,build76
MAIN='Merit77 Reflect77 Weight77 Peak77 Half77 Edit77 OneSide77 Subset77'.split()+['five/'+n for n in 'Payers77 Flat77 Five77 Pivot77 Positive77'.split()]
MORE='Board77 Data77 Example77 improve/Pair77 facet/Facet77 five/Spread77 five/Glue77 five/PairEdit77'.split()
SHOW='Reflect77.normalize Half77.Instance.rate Half77.Instance.short OneSide77.peak Five77.fourAdditions Five77.positive'.split()
def assemble():
    text=standalone.assemble().decode('utf-8').split('#print axioms Sharp76.')[0]
    seen={Path(n).stem for n in standalone.old+build76.MAIN}|{'Std'}
    for name in ['../phase76/next/Sectors76']+MAIN:
        p=D/(name+'.lean')
        lines=[]
        for s in p.read_text(encoding='utf8').splitlines():
            if s.startswith('import '):assert s[7:] in seen,s
            elif not s.startswith('#print axioms '):lines.append(s)
        text+='\n-- '+name+'\nsection\n'+'\n'.join(lines)+'\nend\n'
        seen.add(p.stem)
    text+='\n'+''.join('#print axioms '+n+'\n'for n in SHOW)
    assert not re.search(r'\b(?:axiom|sorry|admit|native_decide|ofReduceBool|unsafe)\b',text)
    return text.encode('utf-8')
if __name__=='__main__':
    b=assemble()
    p=D/'Standalone.lean'
    if '--record'in sys.argv:p.write_bytes(b)
    assert p.read_bytes()==b
    print(len(b),hashlib.sha256(b).hexdigest())
