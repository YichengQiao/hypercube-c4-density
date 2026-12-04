"""Fourteen-edit shortest prefixes at cancellation 23."""
from pathlib import Path
U=Path(__file__).resolve().parents[2]/'phase85/zero'
s=(U/"bank.py").read_text().replace("minc[11]=16;","minc[12]=18;minc[11]=16;").replace("'14','24'","'14','23'")
s=s.replace("i>=13&&a==3","i>=12")
s=s.replace("if(i==12 && c+a==18)for(auto d:deg)if(d>=3){skip=1;break;}","")
s=s.replace("    cc(t,'peel',f)",'''    f=edit(f,"next.insert(canonical(t));","""
    if((i==12&&c+a==18)||(i==13&&c+a==20)){
      static unsigned char u[16384];int lim=0;
      for(int e:t)for(int j:squares[e])u[j]++;
      for(int e:t){
        int v=0;for(int j:squares[e])v+=u[j]>=2;
        if(v+14-i<3){lim=7;break;}
        lim+=max(v-3,0);if(lim>6)break;
      }
      for(int e:t)for(int j:squares[e])u[j]=0;
      if(lim>6)continue;
    }
    if(i>=9){
       unsigned char D[256]={},u[256]={};int h[8]={};
       for(int e:t){++D[e/8];++D[endv(e)];++h[e%8];
          u[e/8]|=1U<<(e%8);u[endv(e)]|=1U<<(e%8);}
       bool stop=false;
       for(int e:t)for(int x:{e/8,endv(e)})if(D[x]==4 && countr_zero(unsigned(u[x]))==e%8){
           int l=-4,b=4;
           for(int j=0;j<8;j++){
               int dx=(u[x]>>j&1)?1:-1;l+=dx*D[x^(1<<j)];b-=dx*h[j];}
           if(l>14-i || (l==14-i && b>14-i))stop=true;
       }
       if(stop)continue;
    }
    next.insert(canonical(t));""")
    cc(t,'peel',f)''')
s=s.replace("i>=12)&&score","i>=13&&a==3||i==13&&c+a==20&&a==2)&&score")
exec(s)
