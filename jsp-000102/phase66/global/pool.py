"""A pairing-independent signed cut test for unrestricted A at 446."""
from pathlib import Path
from itertools import product
from collections import Counter
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess,sys,json, time
import front446
D=Path(__file__).resolve().parent
def main():
    opts_by=([front446.options(i,88 if i==h else 85) for i in range(8)] for h in (0,1,7))
    cases=[]
    # Enumerate the eight admissible half-axis lists with exact total loss 14.
    for h,opts in zip((0,1,7),opts_by):
        def visit(i,old,rem):
            if i==8:
                if rem==0:
                    ell=tuple(q for v in old for q in (v[0]-v[1],v[1]))
                    m=tuple(q for v in old for q in (v[2],v[3]))
                    n302=sum(j!=h and max(v[-2:])>=302 for j,v in enumerate(old))
                    assert sum(m)==68
                    cases.append((h,n302,ell,m))
                return
            for v in opts[i]:
                if v[0]<=rem:visit(i+1,old+[v],rem-v[0])
        visit(0,[],14)
    data='\n'.join(' '.join(map(str,(i,h,*l,*m))) for i,(h,_,l,m) in enumerate(cases))+'\n'
    with TemporaryDirectory() as td:
        exe=Path(td)/'pool'
        subprocess.run(['g++','-O3','-std=c++20',str(D/'pool.cpp'),'-o',str(exe)],check=True)
        out=subprocess.check_output([exe],input=data,text=True)
    cnt=Counter(); remaining=[]
    @__import__('functools').cache
    def cut(S,T):
        left=tuple(i for i in range(16) if S>>i&1)
        right=tuple(i for i in range(16) if not T>>i&1)
        face=sum(sum((x>>(i//2)&1)==i%2 and (x>>(j//2)&1)==j%2 for x in front446.R)%2
                 for i in left for j in right if i//2!=j//2)
        return left,right,face
    for idx,((h,n302,ell,m),line) in enumerate(zip(cases,out.splitlines(),strict=True)):
        i,g,val,S,T=map(int,line.split());assert i==idx and h==g
        left,right,base=cut(S,T)
        bound=136-sum(m[j] for j in left)-sum(m[j] for j in right)+base+2*min(sum(ell[j] for j in left),sum(ell[j] for j in right))
        assert bound==val
        cnt[h,n302,val==68]+=1
        if val==68:remaining.append((i,h,n302,ell,m))
    val=dict(aggregate=[[h,k,b,n] for (h,k,b),n in sorted(cnt.items())],data_sha=sha256(data.encode()).hexdigest(),
             cuts_sha=sha256(out.encode()).hexdigest(),remaining=remaining)
    dest=D/'pool.json'
    if '--record' in sys.argv:dest.write_text(json.dumps(val,separators=(',',':'))+'\n')
    else:assert json.loads(dest.read_bytes())==json.loads(json.dumps(val))
    print(len(cases),len(remaining),sorted((h,k,n) for (h,k,b),n in cnt.items() if b))
if __name__=='__main__':main()

