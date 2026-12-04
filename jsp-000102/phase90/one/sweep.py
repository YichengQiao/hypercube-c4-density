from pathlib import Path
D=Path(__file__).resolve().parent
H=D.parents[1]/'phase89'
def axis(n):
    return [b for b in range(44-6*n,[0,0,34,32,32,28,26,22][n]+1,2)
            if (n,b)!=(4,30)]
s=(H/'single11/sweep.py').read_text().replace("D.parent/'vertical","H/'vertical").replace("D.parent/'pair11","H/'pair11")
s=s.replace('def limits(t):','''def limits(t):
    assert not g.sp.check_output([t/'upper','4','5'],stderr=g.sp.DEVNULL)
    stars=g.sp.check_output([t/'upper','4','6'],stderr=g.sp.DEVNULL).splitlines()
    assert len(stars)==1
    edges=list(map(int,stars[0].split()))
    assert len(edges)==4 and set.intersection(*[{e//8,e//8+(1<<(e%8))}for e in edges])
''').replace('range(max(0,46-6*n),{5:30,6:28,7:22}[n]+1,2)','axis(n)')
s=s.replace('((5,30),(6,28),(7,22))','((5,28),(6,26),(7,22))')
exec(s)
