from tight import *
code="""            
            for(int x=0;x<256;x++)if(plus[x]+minus[x]){
                int mi=0,ma=0;
                for(int i=0;i<8;i++){
                    int y=x^(1<<i), a=l.value(x,i);
                    int b=row[y][0]-5,c=row[y][1]-5;
                    mi+=a==-1?min(-c,b):a?b:-c;
                    ma+=a==-1?max(-b,c):a?c:-b;
                }
                if(12-2*row[x][0]<mi||12-2*row[x][1]>ma)return false;
            }
"""
src=src.replace('if(!changed){',code+'if(!changed){')
src=src.replace('if(k==int(candidates.size()))return test(l,left,split_depth);',"""if(k==int(candidates.size())){
        int seen=0,twice=0,blk[15]={};
        for(auto j:candidates)if(opts[j]){
           int v=faces[j].lift&mask, u=faces[j].lift&~mask;
           if(pc(v)==1){twice|=(seen&v);seen|=v;}
           if(pc(u)==1)++block[countr_zero(unsigned(u))];
        }
        if(mask!=twice)return false;
        bool ok=test(l,left,split_depth);
        return ok;
     }""".replace("int seen=0,twice=0,blk[15]={};","int seen=0,twice=0;fill(block,block+15,0);"))
src=src.replace('struct Case{','struct Case{int block[15];')
src=src.replace('if(li>ui)return false;',"""if(li>ui)return false;
                row[x][0]=li;row[x][1]=ui;""")
src=src.replace('if(!changed){',"""
            for(int p=0;p<15;p++)if(!(mask>>p&1)){
               int x=sw[p]/8,k=sw[p]%8,y=x^(1<<k);
               int nil=0,nmax=0;
               for(int j=0;j<8;j++)if(k!=j){
                  int a=l.value(x,j),b=l.value(y,j);
                  nil+=!a&&!b; nmax+=a!=1&&b!=1;
               }
               if(row[x][0]+row[y][0]+nil>7+block[p]||row[x][1]+row[y][1]+nmax<7+block[p])return false;
            }
            if(!changed){""")
def make(p):
 (p/'field.cpp').write_text(src)
 subprocess.run(['g++','-std=c++20','-O3','-march=native',str(p/'field.cpp'),'-o',str(p/'field')],check=True)
