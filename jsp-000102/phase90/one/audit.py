"""Compare two physical exterior searches at every observed (size,degree) pair."""
from check import *
def examples(t):
    cases={}
    for n in range(2,8):
        rows=load('audit'+str(n))['checked']
        need={k for a in rows for k in range(3)if a[7][k]}
        for b in reversed(axis(n)):
            if not need:break
            with (t/f'w{n}-{b}').open('rb')as f:
                for line in f:
                    w=list(map(int,line.split()));m=14-n;x=w[m]//8+128
                    k=sum(x in {e//8,e//8+2**(e%8)} for e in w[:m])
                    if k in need:cases[n,b,k]=w;need.remove(k)
                    if not need:break
        assert not need
    return cases
s=(H/'single11/audit.py').read_text().replace("D/'alternate.cpp'","t/'alternate.cpp'")
s=g.replace(s,'def build(t):','''def build(t):
    (t/'alternate.cpp').write_text(alt())''')
s=g.replace(s,'46-b','44-b')
s=s[:s.index('        cases={}')]+'''        cases=examples(t)
'''+s[s.index('    else:\n        old='):]
exec(s)
