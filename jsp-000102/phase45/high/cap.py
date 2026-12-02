"""Recover the actual excess of the old Q4 residual over its cap within every high Q7."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations
from zipfile import ZipFile
from collections import Counter
from decimal import Decimal,localcontext
import argparse,json,sys,subprocess,time,resource
H=Path(__file__).resolve().parent;J=H.parents[1]
read=lambda p:json.loads(p.read_bytes())
CAP=80000000000000
def views():
    es=[(x,0) for x in range(0,16,2)]+[(x,i) for side in (1,0) for i in (1,2,3) for x in range(side,16,2) if not x&(1<<i)]
    vv=[]
    for ds in combinations(range(7),4):
        others=[a for a in range(7) if a not in ds]
        for t in range(8):
            fixed=sum((t>>j&1)<<a for j,a in enumerate(others))
            phys=[fixed+sum((x>>j&1)<<a for j,a in enumerate(ds)) for x in range(16)]
            zz=[]
            for x,ia in es:
                i=ds[ia];v=phys[x];zz.append(64*i+(v&((1<<i)-1))+((v>>(i+1))<<i))
            vv.append(zz)
    assert len(vv)==280
    return vv
def records():
    with ZipFile(J/'phase11/latest/.cache/asymptotic-certificate.zip') as z:
        tr=json.loads(z.read('transfer.json'));local=json.loads(z.read('local.json'))
    B=int(tr['floor_used']);catalog={h:int(v) for h,v in tr['scores'].items() if int(v)>B}
    vv=views();labels={h:Counter(sum((int(h,16)>>e&1)<<i for i,e in enumerate(view)) for view in vv) for h in catalog}
    words=sorted({v for c in labels.values() for v in c})
    out=subprocess.check_output([sys.executable,'-B',H/'oracle.py'],input=' '.join(map(str,words)).encode())
    res={int(r.split()[0]):int(r.split()[1]) for r in out.splitlines()};assert sorted(res)==words
    K=Q(read(J/'phase19/stability/final.json')['K']);rows=[]
    for h,v in catalog.items():
        # raw=5R; W7 is six times the sum of the 280 clipped four-face prices.
        tailsum=sum(n*max(res[m]-(1<<40)*CAP,0) for m,n in labels[h].items())
        debit=K*Q(tailsum,5*280)
        fee=Q(tr['penalties'][h])
        rows.append((h,v-B,fee,debit))
    return rows,local,len(words)
if __name__=='__main__':
    rows,_,words=records()
    print('words',words,'min debit',float(min(r[3] for r in rows)))
    for h,v,a,c in sorted(rows,key=lambda z:-(z[1]-z[3])/z[2])[:7]:print(h[:14],float(c),float(1-(v-c)/a),float(v/a))

