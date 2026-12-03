"""Build the 131+131 matcher against the public phase72 source."""
from pathlib import Path
import subprocess,sys
D=Path(__file__).resolve().parent
B=D.parents[1]/'phase72'/'bulk'
def make(d):
    d.mkdir(exist_ok=True,parents=True)
    def write(name,s): (d/name).write_text(s,encoding='utf8')
    def sub(s,a,b):
        assert s.count(a)==1,a
        return s.replace(a,b)
    c=(B/'common.hpp').read_text()
    c=(D/'bank.hpp').read_text()+c[c.index('struct Row'):]
    write('common.hpp',sub(sub(c,'==52','==51'),'==264','==262'))
    e=(B.parent/'repeat/engine.hpp').read_text()
    e=sub(sub(e,'28)>28','27)>27'),'+s<36','+s<37')
    write('engine.hpp',sub(e,'failed++;','failed++;cerr<<"OPEN "<<H;for(G f:{x.graph,y.graph})for(auto a:f)cerr<<" "<<a;cerr<<endl;'))
    g=(B/'gpu.hpp').read_text()
    write('gpu.hpp',sub(sub(sub(g,'int cap=','int width; int cap='),'bank.fill(v);','width=b.b.size();bank.fill(v);'),'&cap,&lo','&cap,&lo,&width'))
    f=(B/'filter.cu').read_text()
    write('filter.cu',sub(sub(f,'int start)','int start,int width)'),'3375360','width'))
    write('scan.cpp',(B/'scan.cpp').read_text())
if __name__=='__main__':
    make(Path(sys.argv[1]))
