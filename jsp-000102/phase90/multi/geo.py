"""D57 least incidence 13, minimum vertical cost 2 or 3 with smallest shore tie break."""
from pathlib import Path
import sys,json
D=Path(__file__).resolve().parent;J=D.parents[1]
V=J/'phase88/arms'
def replace(s,a,b):
    assert a in s,a
    return s.replace(a,b)
def join():
    src=(J/'phase89/single11/geo.py').read_text().split('def join():')[1].split('s=(V/\'geo.py\')')[0]
    code=src[:src.index('       int r=w[m]/8;')]+"''')\n"
    a=globals().copy()
    exec("def one():"+code,a)
    s=a['one']()
    for u,v in [('H[18]','H[19]'),('n==3','n<=3'),('k>=5-n','k>=4-n && k>0'),
       ('n-2-3*z','n-1-3*z'),('m-2-z','m-1-z'),('bound.x[i]=11','bound.x[i]=13'),
       ('hsize==11+n','hsize==13+n'),('hsize<=18','hsize<=19'),
       ('limits[i-m]','limits[1+i-z-m]'),
       ('lane.x[j]==11','lane.x[j]==13'),(']-11)/2',']-13)/2'),
       ('l+r==15 || (l+r==14','l+r>15-z || (l+r==15-z'),
       ('deficit(11-rem)','deficit(13-rem)'),('deficit(5-rem)','deficit(7-rem)')]:
        s=replace(s,u,v)
    return replace(s,'       for(int e:B){used[e]=0;',"""
       if(n>=4){
         if(z==2)for(int x:sites)for(int r=0;r<128;r++)
             if(!bd[r] && (pc(x^r)==1)+bd[x]>=7-n)visit({x,r});
         if(z==3)for(int x:sites)for(int y:sites)if(x<y&&bd[x]+bd[y]>=8-n){
             int t=pc(x^y)==1;
             for(int r=0;r<128;r++)if(!bd[r] && t+(pc(x^r)==1)+(pc(y^r)==1)+bd[x]+bd[y]>=10-n)visit({x,y,r});
         }
       }
       if(n==6){
          if(z==2)for(int x=0;x<128;x++)if(!bd[x])
            for(int i=0;i<7;i++){int y=x^(1<<i);if(y>x&&!bd[y])visit({x,y});}
          if(z==3)for(int x:sites)if(bd[x]==2)
            for(int i=0;i<7;i++){int y=x^(1<<i);if(bd[y])continue;
                for(int j=0;j<7;j++)if(i!=j){
                   int r=x^(1<<j);if(y<r&&!bd[r])visit({x,y,r});
                   r=y^(1<<j);if(!bd[r])visit({x,y,r});
                }
            }
       }
       for(int e:B){used[e]=0;""")
s=(V/'geo.py').read_text()
for a,b in [('dir[7]==7','dir[7]==13'),("(D/'join.cpp').read_text()","join()"),
    ('range(18,(25 if n==m else 33)','range(max(10,44-6*n),(23 if n==m else 45-[0,0,10,12,12,16,18][n])'),('50-b','44-b')]:
    s=replace(s,a,b)
s=replace(s,"    data={}","    for b in range(10,[0,0,10,12,12,16,18][n],2):assert not sp.check_output([t/'upper',str(n),str(3*n-b//2)],stderr=sp.DEVNULL)\n    data={}")
exec(s)
