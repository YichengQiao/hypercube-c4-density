"""D=59,t=15,v=5, no vertical changes, one odd direction."""
from pathlib import Path
J=Path(__file__).resolve().parents[2]
def replace(s,x,y):
    assert x in s,x
    return s.replace(x,y)
def extend():
    s=(J/'phase85/three/extend.cpp').read_text()
    for x,y in [('j<6','j<5'),('m-6+j','m-5+j'),('j==5','j==4'),('limit=root?4:3','limit=final<=6?3:4'),
       ('auto rec=[&]',"""int mask=0;bool fixed[16384]={};
       for(int e:seed){mask^=1<<(e%8);for(int f:squares[e])fixed[f]^=1;}
       auto rec=[&]"""),
       ('if(j==final){inspect(w);return;}',"""if(pc(mask)>1+final-j)return;
       if(j==5)for(int e:seed)if(find(w+m,w+m+5,e)==w+m+5){
           bool yes=0;for(int f:squares[e])if(f/256%8!=7&&!fixed[f])yes=1;
           if(!yes)return;
       }
       if(j>=5 && delta+5*(final-j)<need)return;
       if(j==final){
           for(int l=m+5;l<15;l++){
              bool yes=0;for(int f:squares[w[l]])if(f/256%8!=7&&!parity[f])yes=1;
              if(!yes)return;
           }
           inspect(w);return;}"""),
       ('self(self,j+1,next,delta+step);','mask^=1<<(e%8);self(self,j+1,next,delta+step);mask^=1<<(e%8);')]:
        s=replace(s,x,y)
    return s
s=(J/'phase85/three/geo.py').read_text()
for x,y in [('57','59'),('114','118'),('dir[7]==3','dir[7]==5'),('dir+8)<3','dir+8)<5'),
   ("s=s[:s.index('       if(delta==0)')]+s[s.index('       if(h<3'):]","s=s.replace('vector<int>sites;', 'for(int e:w)if(hit[e]==7)return; vector<int>sites;')"),
   ("(D/'extend.cpp').read_text()","extend()"),('for n in [6,7]:','for n in [5,6,7]:'),
   ('range(18,37,2)','range(42,27 if n==7 else 25,-2)'),('root=int(a<=(20 if n==6 else 24))','root=0')]:
    s=replace(s,x,y)
exec(s)
