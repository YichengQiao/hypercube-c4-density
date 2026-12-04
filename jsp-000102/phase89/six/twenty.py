from pathlib import Path
import sys,subprocess as sp
P=Path(__file__).resolve().parent
def code():
    s=(P/'search.cpp').read_text().replace('s<8','s<9').replace('s+d>=11','s+d>=13')
    z=(P/'inspect.hpp').read_text().replace('B bad[64],three;','B bad[64],three,four;bool idle,hasfour;')
    z=z.replace('three=0;', 'three=four=0;').replace('cnt[e]<=3','cnt[e]<=4').replace('if(cnt[e]==3)three','if(cnt[e]==4)four|=1ull<<nn;if(cnt[e]>=3)three')
    z=z.replace('if(j==9)', 'if(j==9)')
    z=z.replace('min(9-n,popcount(c&three))<left','min(9-n,popcount(c&three))+bool(c&four)<left')
    z=z.replace('a[n]=e;dfs(c&~bad[k],n+1,left-g);','a[n]=e;dfs(c&~bad[k]&(cnt[e]==4?~four:~0ull),n+1,left-g);')
    z=z.replace('dfs((1ull<<nn)-1,0,10);','idle=false;dfs((1ull<<nn)-1,0,11);idle=true;dfs(((1ull<<nn)-1)&~four,0,12);')
    z=z.replace('if(left==0)', 'if(idle&&n==9)return; if(left==0)')
    z=z.replace('if(num[f]>3)','if(num[f]>2)').replace('int C=19','int C=20').replace('C+=e==first;','return;')
    z=z.replace('if(!pin(l,edge(e/8^(1<<k),e%8),b))','if((b||idle||(hasfour&&cnt[e]!=4))&&!pin(l,edge(e/8^(1<<k),e%8),b))')
    z=z.replace('done[n]++;Links l;','done[n]++;Links l;hasfour=any_of(a.begin(),a.begin()+n,[&](int e){return cnt[e]==4;});')
    z=z.replace('if(n==9){finish(l);return;}', '''if(n==9){finish(l);return;}
   if(idle&&n==8){
     for(int x=0;x<256;x++)for(int j=0;j<8;j++)if(!(x>>j&1)){
       int e=edge(x,j);
       if(cnt[e]||any_of(a.begin(),a.begin()+n,[&](int f){return co(f,e);}))continue;
       Links u=l;if(!on(u,e))continue;
       a[n]=e;extend(u,n+1,0);
     }
     return;
   }''')
    z=z[:z.index('    pair<int,int> range')]+(P/'one.inc').read_text()+z[z.index('    return true;\n }\n void finish'):]
    return s.replace('#include "inspect.hpp"',z)
def build(out):
    sp.run(['g++','-std=c++20','-O3','-march=native','-I',P,'-I',P.parent/'optimal','-x','c++','-','-o',out],input=code().encode(),check=True)
if __name__=='__main__':build(sys.argv[1])
