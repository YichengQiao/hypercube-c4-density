"""Stage the preceding rectangle search with the 2+2 links enabled."""
from replay import *
def build(d,fast=True):
    src=(D/'rectangle.cpp').read_text()
    src=src.replace('nh[i]+nh[j]<5?0:','')
    src=src.replace('mags[8][9]','mags[8][16]')
    (d/'rectangle.cpp').write_text(src)
    r=(here/'paired.cpp').read_text().replace('../../phase80/facet/rectangle.cpp','rectangle.cpp')
    (d/'paired.cpp').write_text(r)
    m=(here/'close.cpp').read_text()
    if fast:
        # Stage identical lazy link cache to phase81/q4.
        p=(D/'multi.cpp').read_text()
        core=p[p.index('using Ft='):p.index('void go(int a)')]
        core=core.replace('>=17','>=16')
        m=m.replace('int main(int ac',core+'\nint main(int ac')
        m=m.replace('build();roles','build();prepareCache();roles')
        m=m.replace('vector<int>B,C;',"""vector<int>B,C;vector<U>cache(a);
             auto force=[&](int b){if(!cache[b])cache[b]=Link(a,b).match(0).force;return cache[b];};""")
        m=m.replace('leaf(a,b,c,d',"""cached={force(b),forceAt(c,d),force(c),forceAt(b,d)};
           if(cap[b]+cap[c]+bd+cd==78&&(cached[0]&cached[1]&cached[2]&cached[3])){
               ++matchok[k];return;
           }
           leaf(a,b,c,d""")
        src=src.replace('void leaf(', 'Array cached;\nvoid leaf(')
        src=src.replace('ms[i]=links[i].match(0);assert(ms[i].cap==cap[i]);','ms[i]={cap[i],cached[i]};')
        src=src.replace(' U adj[32]{};\n Link(int i,int j){', ''' U adj[32];int i,j;bool ready;
 Link(int a,int b):i(a),j(b),ready(false){}
 void init(){ready=true;memset(adj,0,sizeof adj);''')
        src=src.replace('Mask match(U ban){','Mask match(U ban){if(!ready)init();')
        (d/'rectangle.cpp').write_text(src)
    (d/'close.cpp').write_text(m)
    sp.run(['g++','-std=c++20','-O3','-march=native',d/'close.cpp','-o',d/('fast' if fast else 'close')],check=True)
if __name__=='__main__':build(Path(sys.argv[1]))
