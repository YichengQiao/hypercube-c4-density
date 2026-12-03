"""Direct cut inequalities and a generating-function count for the 63 labelled pairing searches."""
from collections import Counter
from functools import cache
from itertools import groupby
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,time,json,sys
import front446
D=Path(__file__).resolve().parent
@cache
def ways(ell):
    """Coefficient of prod_(i,j)(1-z_i z_j)^(-1), over distinct normal axes."""
    if not any(ell):return 1
    i=next(i for i,n in enumerate(ell) if n)
    b=list(ell);t=b[i];b[i]=0;dest=[j for j in range(i+1,16) if i//2!=j//2 and b[j]]
    def div(k,r):
        if not r:return ways(tuple(b))
        if k==len(dest):return 0
        j=dest[k];a=b[j];n=0
        for take in range(min(a,r)+1):
            b[j]=a-take;n+=div(k+1,r-take)
        b[j]=a;return n
    return div(0,t)
@cache
def capacity(mask):
    sel=[i for i in range(16) if mask>>i&1]
    return tuple(sum(sum((x>>(i//2)&1)==i%2 and (x>>(j//2)&1)==j%2 for x in front446.R)%2
                     for i in sel if i//2!=j//2) for j in range(16))
def run():
    start=time.process_time()
    rows=json.loads((D/'pool.json').read_bytes())['remaining']
    expected=json.loads((D/'residual.json').read_bytes())['report']
    data='\n'.join(' '.join(map(str,(i,h,*ell,*m))) for i,h,k,ell,m in rows)+'\n'
    with TemporaryDirectory() as td:
        exe=Path(td)/'pairs'
        subprocess.run(['g++','-std=c++20','-O3',str(D/'regular.cpp'),'-o',str(exe)],check=True)
        output=subprocess.check_output([exe,'--cuts'],input=data,text=True).splitlines()
    n=0;bad=0;okay=0;visited=set();yes=set()
    for line in output:
        a=line.split();i,h,k,l,m=rows[n]
        if a[0] in ('cut','pair'):
            p=tuple(map(int,a[2 if a[0]=='cut' else 1:]))
            assert len(p)==7 and p==tuple(sorted(p)) and p not in visited
            seen=Counter()
            for z in p:
                x,y=divmod(z,16);assert x<y and x//2!=y//2
                seen.update((x,y))
            assert [seen[j] for j in range(16)]==l;visited.add(p)
            if a[0]=='pair':
                yes.add(p);okay+=1;continue
            S=int(a[1]);c=list(capacity(S))
            for z in p:
                x,y=divmod(z,16)
                if S>>x&1:c[y]+=2
                if S>>y&1:c[x]+=2
            assert sum(min(v,a) for v,a in zip(c,m)) < sum(a for j,a in enumerate(m) if S>>j&1)
            bad+=1
        else:
            j,h1,nn,pp=map(int,a);assert j==i and h==h1 and nn==len(visited)==ways(tuple(l))
            assert pp==len(yes) and sorted(yes)==sorted(map(tuple,expected[n][2]))
            n+=1;visited.clear();yes.clear()
    assert n==len(rows)
    print(dict(half_rows=n,independent_strict_cuts=bad,kept=okay,python_cpu=round(time.process_time()-start,3)))
if __name__=='__main__':run()

