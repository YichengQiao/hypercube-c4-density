"""Test every isolated-addition prefix against projected charges."""
from bank import *
def compile14(t):
    a.g.P=D
    src=(a.D/'alone.py').read_text().split("def make(t):")[1].split("def run(t):")[0]
    src="def make(t):\n    "+src[src.index("s=(B/"):]
    src=edit(src,"'defects==48'","'defects==50'")
    table={};exec((D.parents[1]/'phase84/v7/acc.py').read_text(),table)
    src=edit(src,"cc(t,'fld14',s)","cc(t,'fld14',table(s))")
    e=dict(a.__dict__,cc=cc,table=table['table']);exec(src,e);e['make'](t)
def run(t,lo,n):
    st=cpu()
    raw=(t/'w14').read_bytes()
    assert sha(raw)==json.loads((D/'bank.json').read_bytes())['checked'][1]
    w=raw.splitlines(True)[lo:lo+n]
    assert len(w)==n
    s=(a.D/'alone.py').read_text().split("def run(t):")[1].split("def receipt")[0]
    s="def run(t):\n    "+s[s.index("p=sp.run([t/'m14'"):]
    s=edit(s,"(0,10,22)","(24,)")
    s=edit(s,"f'a{d}'","f'tail{lo}'")
    e=dict(a.__dict__,st=st,lo=lo,raw=raw,W=b''.join(w));exec(s,e)
    data=e['run'](t)
    data.append((t/f'tail{lo}').read_text().splitlines())
    rep(D/f'iso{lo}-{n}.json',dict(checked=data,cpu=cpu()-st,rss=resource.getrusage(-1).ru_maxrss))
if __name__=='__main__':
    if not __debug__:raise ValueError
    t=Path(sys.argv[1]).resolve()
    if sys.argv[2]=='make':compile14(t)
    else:run(t,*map(int,sys.argv[2:4]))
