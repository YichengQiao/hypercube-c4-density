"""Cache equal degree intervals at unlinked vertices and truth tables."""
from quickfield import *
def speed(t,n="field"):
    src=(t/'quick.cpp').read_text()
    at=src.index("int both=15")
    end=src.index("if(mg==-5)",at)
    body=src[at:end].replace("f.S","S").replace("opts[j]","opt")
    table="""struct Truth {int both,either,mg,mo;};
Truth tab[16][16][16][2][2];
void filltab(){
for(int yes=0;yes<16;yes++)for(int no=0;no<16;no++)
for(int S=1;S<16;S++)for(int opt=0;opt<2;opt++)for(int left=0;left<2;left++){
"""+body+"""tab[yes][no][S][opt][left]={both,either,mg,mo};
}}
"""
    src=src[:at]+"""auto [both,either,mg,mo]=tab[yes][no][f.S][bool(opts[j])][left>0];
                """+src[end:]
    src=src.replace("struct Case{",table+"struct Case{")
    src=src.replace("int all=stoi","ios::sync_with_stdio(false);cin.tie(nullptr);filltab();int all=stoi")
    src=src.replace("int qU=0,", """bool used[256]={};
            for(int x=0;x<256;x++)if(l.parent[x]!=x)used[x]=used[l.parent[x]]=1;
            int qU=0,""")
    src=src.replace("int yes=0,no=0;for(int i", """if(!used[x]){row[x]={0,8,0,0,0};continue;}
                int yes=0,no=0;for(int i""")
    src=src.replace("const int K=22-3*r;", "int copyrow[2]={-1,-1}; const int K=22-3*r;")
    src=src.replace("auto [lo,hi,u,g,h]=row[x];int li", """if(!used[x]){
                    auto &idx=copyrow[pc(x)%2];
                    if(idx>=0){row[x]=row[idx];continue;}idx=x;
                }
                auto [lo,hi,u,g,h]=row[x];int li""")
    (t/'cached.cpp').write_text(src)
    sp.run(['g++','-march=native','-std=c++20','-O3',t/'cached.cpp','-o',t/n],check=True)
if __name__=='__main__':
    speed(Path('/tmp/k384'),'cheap')
