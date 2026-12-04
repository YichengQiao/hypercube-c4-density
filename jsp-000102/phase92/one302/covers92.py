"""Give one explicit covering site per (test word, parent far label)."""
from word92 import *
from itertools import permutations
from functools import lru_cache
def words(f):return [(f>>(64*i))%(1<<64)for i in range(7)]
def edge(u,j):return 1<<(64*j+u%(1<<j)+((u>>(j+1))<<j))
def permute(w,perm,t):
    z=0
    for x in range(128):
        y=t^sum(((x>>j)&1)<<perm[j] for j in range(7))
        for j in range(7):
            if not (x>>j)&1 and w&edge(x,j):z|=edge(y,perm[j])
    return z
def validate(X,cores,L):
    q=[v.bit_count() for v in words(X[0][-1])]
    assert all([v.bit_count() for v in words(z)]==q for _,_,z in X)
    ps=[p for p in permutations(range(7))if [q[j]for j in p]==q]
    @lru_cache(None)
    def mapped(a,m,t):
        return permute(cores[a],ps[m],t)
    Y={i:f for i,d,f in X}
    for a,i,m,t,u in L:
        assert 0<=a<len(cores) and 0<=m<len(ps) and 0<=u<128 and 0<=t<128
        assert mapped(a,m,t)&~(Y[i]|sum(edge(u,j)for j in range(7)))==0
def go(ex,k):
    X=selected(k)
    C=json.load(gzip.open(P/f'price{k}.gz'))['checked']['inp']['F']
    raw=[f'{k} {len(X)} {len(C)}']
    raw+=[' '.join(map(str,words(z)))for z in [v[-1]for v in X]+C]
    s=subprocess.check_output([ex],input=('\n'.join(raw)+'\n').encode())
    arr=[]
    for l in s.splitlines():
        a,i,m,t,u=map(int,l.split())
        arr.append((a,X[i][0],m,t,u))
    validate(X,C,arr)
    print(k,collections.Counter(a for a,*_ in arr))
    setfile(f'links{k}.gz',dict(checked=arr))
def main():
    with tempfile.TemporaryDirectory()as td:
        cpp=Path(td)/'site.cpp';ex=cpp.with_suffix('')
        base=(B/'transfer.cpp').read_text()
        cpp.write_text(base[:base.index('     for(U x=b[6]')] + (P/'site.inc').read_text())
        subprocess.run(['g++','-std=c++20','-O3','-march=native',cpp,'-o',ex],check=True)
        for k in(2,7):go(ex,k)
    print('cpu',cpu())
if __name__=='__main__':
    if not __debug__:raise ValueError
    main()
