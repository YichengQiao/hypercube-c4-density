"""Use the earlier asymmetric scan, with a frame per orientation, to cross-check complete rows."""
from pathlib import Path
import sys,tempfile,subprocess
from sample import bank
D=Path(__file__).resolve().parent
R=D.parent/'repeat'
sys.path.insert(0,str(R))
from cpu import make
def audit(rows,checks):
    with tempfile.TemporaryDirectory()as tmp:
        s=Path(tmp,'main.cpp')
        text=make((R/'scan.cpp').read_text())
        line='V req=sub(sub({85,85,85,85,85,85},spectrum(q[0])),spectrum(q[1]));'
        assert text.count(line)==1
        s.write_text(text.replace(line,'V req;for(int &a:req){cin>>a;a=85-a;}'))
        exe=Path(tmp,'scan')
        subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(R),s,'-o',exe],check=True)
        head='122\n'+''.join(' '.join(map(str,g[:6]))+'\n'for g in bank())
        out=subprocess.check_output([exe,'bulk'],input=head*2+''.join(f'{c[0]} {v}\n'for v,c in zip(rows,checks,strict=True)),text=True,timeout=150)
    for a,c in zip(out.splitlines(),checks,strict=True):
        b=list(map(int,a.split()))
        assert b[0]==c[0] and b[-3:]==c[-3:]
    print('asymmetric cross-check of',len(checks),'rows passed')

