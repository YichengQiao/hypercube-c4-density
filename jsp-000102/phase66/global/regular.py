"""Regular A at 446: every signed loss pairing of the finite signed-frontier rows."""
from itertools import product
from tempfile import TemporaryDirectory
from pathlib import Path
from collections import Counter
import json, subprocess, sys, time
import front446
D=Path(__file__).resolve().parent
def run():
    data=[];rows=[]
    for h in (0,1,7):
        opts=[[v for v in front446.options(i,88 if i==h else 85) if i==h or max(v[-2:])<302] for i in range(8)]
        for r in product(*opts):
            if sum(v[0] for v in r)!=14:continue
            ell=[q for v in r for q in (v[0]-v[1],v[1])]
            m=[q for v in r for q in (v[2],v[3])]
            assert sum(m)==68
            data.append(' '.join(map(str,(len(rows),h,*ell,*m))))
            rows.append(dict(heavy=h,ell=ell,demands=m))
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'regular'
        subprocess.run(['g++','-O3','-std=c++20',str(D/'regular.cpp'),'-o',str(exe)],check=True)
        result=subprocess.check_output([exe],input='\n'.join(data)+'\n',text=True)
    n=Counter()
    for row,line in zip(rows,result.splitlines(),strict=True):
        q,h,leaves,hits=map(int,line.split())
        assert rows[q]==row and row['heavy']==h
        row.update(leaves=leaves,hits=hits)
        n[h,'inputs']+=1;n[h,'rows_pass']+=int(hits>0)
        n[h,'tested']+=leaves;n[h,'pass']+=hits
    file=D/'regular.json';out=dict(rows=rows,counts=[[h,k,v] for (h,k),v in sorted(n.items())])
    if '--record' in sys.argv:file.write_text(json.dumps(out,separators=(',',':'))+'\n')
    else:assert json.loads(file.read_bytes())==out
    print(out['counts'])
if __name__=='__main__':run()

