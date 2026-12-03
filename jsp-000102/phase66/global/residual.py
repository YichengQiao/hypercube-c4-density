from pathlib import Path
from collections import Counter
from tempfile import TemporaryDirectory
from itertools import permutations,product
import json,sys,subprocess
D=Path(__file__).resolve().parent
def main():
    rows=json.loads((D/'pool.json').read_bytes())['remaining']
    data='\n'.join(' '.join(map(str,(i,h,*l,*m))) for i,h,z,l,m in rows)+'\n'
    with TemporaryDirectory() as td:
        exe=Path(td)/'pairs'
        subprocess.run(['g++','-O3','-std=c++20',str(D/'regular.cpp'),'-o',str(exe)],check=True)
        out=subprocess.check_output([exe],input=data,text=True).splitlines()
    reports=[];vec=[];summary=Counter();canon={}
    for line in out:
        s=line.split()
        if s[0]=='pair':
            vec.append(tuple(map(int,s[1:])))
            continue
        i,h,n,f=map(int,s);j,hh,z,ell,m=rows[len(reports)];assert (i,h)==(j,hh) and f==len(vec)
        summary[h,z,'tested']+=n;summary[h,z,'pass']+=len(vec);reports.append([i,n,vec])
        for pair in vec:
            orbit=[]
            for a,b in product(permutations((1,2,3)),permutations((4,5,6))):
                rr=(0,*a,*b,7)
                for pp in (rr,tuple(({1:4,2:5,3:6,4:1,5:2,6:3}.get(x,x) for x in rr))):
                    if pp[h]!=h:continue
                    trans=lambda x:2*pp[x//2]+x%2
                    mapped=tuple(sorted(tuple(sorted((trans(u//16),trans(u%16)))) for u in pair))
                    ms=tuple(m[2*pp.index(x//2)+x%2] for x in range(16))
                    orbit.append((h,mapped,ms))
            key=min(orbit)
            canon.setdefault(key,(i,pair))
        vec=[]
    assert len(reports)==len(rows)
    file=D/'residual.json';result=dict(report=reports,summary=[[h,z,k,v] for (h,z,k),v in sorted(summary.items())],
                                      representatives=sorted(canon.values()))
    if '--record' in sys.argv:file.write_text(json.dumps(result,separators=(',',':'))+'\n')
    else:assert json.loads(file.read_bytes())==json.loads(json.dumps(result))
    print(result['summary'],len(canon))
if __name__=='__main__':main()

