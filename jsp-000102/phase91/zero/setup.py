from bank import *
sys.path.insert(0,str(D.parents[1]/'phase87/prior'))
import roll
def build(t):
    env=dict(__file__=str(D/'isolated.py'),__name__='lib')
    exec((U/'isolated.py').read_text().replace("defects==50","defects==52"),env)
    env['compile14'](t)
    roll.mk(t);roll.fieldmake(t)
    roll.compile(t)
    st=(D.parents[1]/'phase88/flat/fast.py').read_text().split("    sp.run(")[0]+"    return s"
    env={'__file__':str(D/'mask.py')};exec(st,env)
    s=env['build'](t)
    cc(t,'switch',s)
    for k in ('field','quick','cached'):
        p=t/(k+'.cpp')
        if p.exists():cc(t,k,edit(p.read_text(),'defects==57','defects==59'))
    s=s[:s.index('// Given the roles')]+s[s.index('int main('):]
    s=s[:s.index('    for(int x=0;x<256;x++){',s.index('int main('))]+s[s.index('    if(argc==1)'):]
    for x,y in [('Shape s(15)','Shape s(14)'),('<15;', '<14;'),('32767^m','16383^m'),('<1+3*r','<2+3*r'),
         ('int r=pc(m);','int r=pc(m);if(r>6)continue;'),('fill(E,E+6,0);','copy(fine[1][1][0],fine[1][1][0]+6,E);')]:s=edit(s,x,y)
    cc(t,'roles14',s)
    (t/'field').replace(t/'scalar')
    (t/'cached').replace(t/'field')
if __name__=='__main__':build(Path(sys.argv[1]))
