from accelerate import *
def quick(t):
    src=(t/'field.cpp').read_text()
    src=src.replace('struct Case{','struct Case{vector<int>site;')
    src=src.replace('int defects=0;','''int deg[256]={};
        for(int e:w){deg[e/8]++;deg[(e/8)^(1<<(e%8))]++;}
        for(int x=0;x<256;x++)if(deg[x])site.push_back(x);
        stable_sort(site.begin(),site.end(),[&](int x,int y){return deg[x]>deg[y];});
        int defects=0;''')
    src=src.replace('bool ok=test(l,left,split_depth);',(HERE/'earlyfield.inc').read_text()+'bool ok=test(l,left,split_depth);')
    src=src.replace('struct Case{','struct Case{unsigned req;')
    src=src.replace('room=candidates.size()', """
        int times[15]={};req=0;
        for(int j:candidates){unsigned m=faces[j].lift&mask;if(pc(m)==1)times[countr_zero(m)]++;}
        for(int j=0;j<15;j++)if(times[j]==2)req|=1<<j;
        auto hard=[&](int j){return pc(faces[j].lift)!=2||(req&faces[j].lift);};
        stable_partition(candidates.begin(),candidates.end(),hard);
        room=candidates.size()""")
    src=src.replace('variable=pc(f.S)==2;', 'variable=pc(f.S)==2&&!(req&f.lift);')
    src=src.replace('bool visit(Links l,','bool visit(Links &l,')
    (t/'quick.cpp').write_text(src)
    sp.run(['g++','-march=native','-std=c++20','-O3',t/'quick.cpp','-o',t/'field'],check=True)
if __name__=='__main__':
    t=Path('/tmp/k384');quick(t)
    print(step(t,json.loads((t/'sample').read_text()))[0])
