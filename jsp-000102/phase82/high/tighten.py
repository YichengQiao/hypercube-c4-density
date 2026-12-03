"""Single-private exchanges and star tests for distance 17 only."""
from price import *
import price
def build(t):
    price.build(t)
    upgrade(t)
def upgrade(t):
    p=t/'field.cpp'
    s=p.read_text()
    a=field.src.index('// Change the entire target star')
    b=field.src.index('for(int x=0;x<256;x++)if(plus[x]+minus[x]){',a)
    z=field.src[a:b].replace('pc(danger)<=gain','pc(danger)<gain || (pc(danger)==gain&&a+b+gain>2)')
    s=s.replace('if(!changed){',z+'\nif(!changed){')
    before='if(mask!=seen)return false;'
    after=r"""
        for(int q=mask^twice;q;q&=q-1){
           if(r==5)return false;
           int single=q&-q, remain=mask^single;
           for(int j:candidates)if(opts[j]&&(faces[j].lift&mask)==single){
               for(int y=(faces[j].lift&~mask);y;y&=y-1){
                   int drop=y&-y,one=0,two=0,num=0;
                   for(int f:candidates)if(opts[f]&&!(faces[f].lift&drop)){
                       ++num;int a=faces[f].lift&remain;
                       if(pc(a)==1){two|=one&a;one|=a;}
                   }
                   if(two!=remain||num<3*r-2)return false;
               }
           }
        }
"""
    assert s.count(before)==1
    s=s.replace(before,before+after)
    s=s.replace('struct Case{','struct Case{int loss[17]={};')
    s=s.replace('assert(defects==55);','''assert(defects==55);
        for(auto f:faces)if(pc(f.lift)%2==0)
            for(int j=0;j<17;j++)loss[j]+=bool(f.lift>>j&1);
''')
    s=s.replace('int drop=y&-y,one=0,two=0,num=0;', '''int drop=y&-y,one=0,two=0,num=0;
                   if(loss[countr_zero((unsigned)q)]+loss[countr_zero((unsigned)y)]<8)return false;''')
    p.write_text(s);cc(p,t/'field')
    p=t/'mark.cpp';s=p.read_text()
    before='if(ok)kept.push_back(m);'
    s=s.replace(before,r"""
   if(!ok)continue;
   for(int v=m;v&&ok;v&=v-1){
       int bit=v&-v,rest=m^bit;
       int sole=ray[countr_zero((unsigned)v)]&par[m]&sing[m];
       if(pc(sole)>=2)continue;
       if(r==5){ok=false;break;}
       int add=fs[countr_zero((unsigned)sole)]&~m;
       for(int y=add;y&&ok;y&=y-1){
           if(pc(ray[countr_zero((unsigned)v)]&~odd)+pc(ray[countr_zero((unsigned)y)]&~odd)<8){ok=false;break;}
           int rem=par[m]&~ray[countr_zero((unsigned)y)];
           if(pc(touched[rest]&rem)<3*r-2){ok=false;break;}
           for(int x=rest;x&&ok;x&=x-1)
               if(pc(ray[countr_zero((unsigned)x)]&rem&sing[rest])<2)ok=false;
       }
   }
"""+before)
    p.write_text(s);cc(p,t/'mark')

