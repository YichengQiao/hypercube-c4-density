"""All placements of the omitted edit, with no shore restrictions."""
from alone import *
def faces(e):
    x,i=divmod(e,8)
    return {(x&~(1<<j),min(i,j),max(i,j))for j in range(8)if i!=j}
def solve(t):
    cc(t,'fld15',replace(field.src,'defects==53','defects==55'))
    E={e:faces(e)for e in range(2048)if not e>>3>>(e%8)&1}
    rows=(t/'a22').read_text().splitlines();out=[]
    assert len(rows)==2
    for row in rows:
        s,n,*v=map(int,row.split());w=v[:14];m=v[14:]
        assert n==len(m)
        f=set().union(*[E[e]for e in w])
        xs=[e for e,fs in E.items() if not fs&f]
        b=''.join(' '.join(map(str,[e,n,*w,e,*m]))+'\n'for e in xs).encode()
        y=sp.check_output([t/'fld15','1','32'],input=b)
        ar=[list(map(int,l.split())) for l in y.splitlines()]
        assert [r[0]for r in ar]==xs and all(r[1]==n and len(r)==3 for r in ar)
        out.append([row,len(xs),sum(r[2]for r in ar),g.sha(b),g.sha(y)])
    return out
if __name__=='__main__':
    if not __debug__:raise ValueError
    st=cpu();t=Path(sys.argv[1]).resolve()
    receipt(D/'last.json',dict(checked=solve(t),cpu=cpu()-st))
