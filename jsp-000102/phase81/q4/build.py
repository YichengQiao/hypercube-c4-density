"""Create a staged chamber enumerator with lazy matching objects."""
from pathlib import Path
import sys,subprocess
here=Path(__file__).resolve().parent
D=here.parents[1]/'phase80/facet'
def build(d):
    m=(D/'multi.cpp').read_text()
    r=(D/'rectangle.cpp').read_text()
    r=r.replace('void leaf(', 'Array cached;\nvoid leaf(')
    r=r.replace('ms[i]=links[i].match(0);assert(ms[i].cap==cap[i]);',
                'ms[i]={cap[i],cached[i]};')
    r=r.replace(' U adj[32]{};\n Link(int i,int j){',
        ''' U adj[32]; int i,j; bool ready;
 Link(int a,int b):i(a),j(b),ready(false){}
 void init(){ready=true;memset(adj,0,sizeof adj);''')
    r=r.replace('Mask match(U ban){','Mask match(U ban){if(!ready)init();')
    m=m.replace('leaf(a,b0,c0,d,f,','cached={mf(b0),forceAt(c0,d),mf(c0),forceAt(b0,d)}; leaf(a,b0,c0,d,f,')
    m=m.replace('if(it++%atoi(av[2])!=0)', 'if(it++%atoi(av[2])!=(ac>5?atoi(av[5]):0))')
    (d/'rectangle.cpp').write_text(r)
    (d/'near.cpp').write_text(m)
    subprocess.run(['g++','-std=c++20','-march=native','-O3',d/'near.cpp','-o',d/'fast'],check=True)
if __name__=='__main__':build(Path(sys.argv[1]))
