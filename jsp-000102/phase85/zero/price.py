from bank import *
def make(t):
    cc(t,'m15',(a.B/'connected/mark.cpp').read_text())
    v=D.parents[1]/'phase84'
    env=dict(V=v/'v7',edit=edit)
    exec((v/'one9/acc.py').read_text().replace('from geo import *',''),env)
    cc(t,'fld15',env['table'](edit(a.field.src,'defects==53','defects==57')))
def run(t,lo,n):
    st=cpu()
    env=dict(a.__dict__,D=D)
    s=(a.D/'density.py').read_text().split("if __name__")[0].split("from alone import *")[1]
    s=s[:s.index("    cc(t,'m15'")]+s[s.index("    inf=[]"):]
    exec(s,env)
    q=env['go'](t,'finish','finish.txt',lo,n)
    rep(D/f'price{lo}.json',dict(checked=q,cpu=cpu()-st))
if __name__=='__main__':
    t=Path(sys.argv[1]).resolve()
    if sys.argv[2]=='make':make(t)
    else:run(t,*map(int,sys.argv[2:4]))
