from cases import *
def enhance(t):
    src=(J/'phase80/connected/mark.cpp').read_text()
    src=src.replace('vector<int> kept;',"""vector<int> kept,stars0;
    int at[256]={};
    for(int j=0;j<15;j++){at[s[j]/8]|=1<<j;at[endv(s[j])]|=1<<j;}
    for(int c:at)if(c)stars0.push_back(c);""")
    src=src.replace('if(ok)kept.push_back(m);',(HERE/'early.inc').read_text()+'if(ok)kept.push_back(m);')
    src=src.replace('int main(){',(HERE/'duals.inc').read_text()+'int main(){initcost();')
    src=src.replace('if(ok)kept.push_back(m);',(HERE/'force.inc').read_text()+'if(ok)kept.push_back(m);')
    (t/'new.cpp').write_text(src)
    sp.run(['g++','-march=native','-I',str(P),'-std=c++20','-O3',t/'new.cpp','-o',t/'mark'],check=True)
if __name__=='__main__':
    t=Path('/tmp/k384');enhance(t)
    if not (t/'sample').exists():
        meta,W=read(t/'small.gz')
        (t/'sample').write_text(json.dumps(W[::1000]))
    print(step(t,json.loads((t/'sample').read_text()))[0])
