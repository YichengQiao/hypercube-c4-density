from twenty import sp,P,sys
def code():
    s=(P/'search.cpp').read_text()
    z=(P/'inspect.hpp').read_text().replace('B bad[64],three;','B bad[64],three,four;int loose,hurt;')
    z=z.replace('three=0;', 'three=four=0;').replace('cnt[e]<=3','cnt[e]<=4').replace('if(cnt[e]==3)three','if(cnt[e]==4)four|=1ull<<nn;if(cnt[e]>=3)three')
    z=z.replace('min(9-n,popcount(c&three))<left','min(9-n,popcount(c&three))+bool(c&four)<left')
    z=z.replace('a[n]=e;dfs(c&~bad[k],n+1,left-g);','a[n]=e;dfs(c&~bad[k]&(cnt[e]==4?~four:~0ull),n+1,left-g);')
    z=z.replace('dfs((1ull<<nn)-1,0,10);','dfs((1ull<<nn)-1,0,11);')
    z=z.replace('if(num[f]>3)','if(num[f]>2)').replace('int C=19','int C=20').replace('C+=e==first;','return;')
    z=z.replace('bool b=num[ix[e][k]]>0;', 'bool b=num[ix[e][k]]>0&&ix[e][k]!=loose;')
    z=z.replace('k=cnt[e];for(int v:', 'k=cnt[e]-(e==hurt);for(int v:').replace('cnt[e]+7','cnt[e]+7-(e==hurt)').replace('p+=pos&&num[i]==1;', 'p+=pos&&num[i]==1&&i!=loose;')
    z=z.replace('for(int i=0;i<n;i++)if(!on(l,a[i]))return;\n    ok[n]++;extend(l,n,0);',r'''
    auto visit=[&](auto&& self, Links& u, int pos)->void{
      if(pos==n){if(loose>=0){ok[n]++;extend(u,n,0);}return;}
      int e=a[pos];
      if(loose==-1){
        for(int k=0;k<8;k++)if(e%8!=k&&num[ix[e][k]]==1&&!del[edge((e/8)^(1<<k),e%8)]){
           Links v=u;loose=ix[e][k];hurt=e;
           if(on(v,e))self(self,v,pos+1);
           loose=-1;hurt=-1;
        }
      }
      if(cnt[e]<4&&on(u,e))self(self,u,pos+1);
    };hurt=loose=-1;visit(visit,l,0);''')
    return s.replace('#include "inspect.hpp"',z)
def build(out):
    sp.run(['g++','-std=c++20','-O3','-march=native','-I',P,'-I',P.parent/'optimal','-x','c++','-','-o',out],input=code().encode(),check=True)
if __name__=='__main__':build(sys.argv[1])
