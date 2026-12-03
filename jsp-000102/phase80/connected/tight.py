from pathlib import Path
import subprocess
here=Path(__file__).resolve().parent
src=(here.parents[1]/'phase79/lights/local.cpp').read_text()
addition="""
            // Change the entire target star to either of two odd stars.
            for(int x=0;x<256;x++) if(plus[x]+minus[x]){
                auto [lo,hi,u,g,h]=row[x];
                int a=plus[x],b=minus[x];
                for(int t=0;t<2;t++){
                    int gain=t?8-2*hi+b-a:b-a;
                    if(gain<0)continue;
                    int danger=0;
                    for(int i=0;i<8;i++)if(l.value(x,i)!=t)
                     for(int j=0;j<i;j++)if(l.value(x,j)!=t){
                        int y=x^(1<<i), z=x^(1<<j);
                        int p=st[8*(y&~(1<<j))+j],q=st[8*(z&~(1<<i))+i];
                        if(p<0&&q>=0&&!(mask>>q&1)&&l.value(y,j)!=0)danger|=1<<q;
                        if(q<0&&p>=0&&!(mask>>p&1)&&l.value(z,i)!=0)danger|=1<<p;
                     }
                    if(pc(danger)<=gain)return false;
                }
            }
"""
src=src.replace('if(!changed){', addition+'if(!changed){')
def make(p):
 (p/'tight.cpp').write_text(src)
 subprocess.run(['g++','-std=c++20','-O3','-march=native',str(p/'tight.cpp'),'-o',str(p/'tight')],check=True)
def compress(a,b,c):
 with a.open() as aa,b.open() as bb,c.open('w')as cc:
  for sa,sb in zip(aa,bb,strict=True):
   y=sa.split();x=sb.split()
   assert y[0]==x[0] and y[1]==x[1]
   if x[3:]:print(x[0],len(x)-3,*y[2:17],*x[3:],file=cc)
