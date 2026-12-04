from pathlib import Path
import subprocess as sp
P=Path(__file__).resolve().parent
J=P.parents[1]
def build(t):
 s=(J/'phase81/axis/upper.cpp').read_text()
 s=s.replace(' Shapes layer',''' if(L==14){
    assert(target==23);
    minc[12]=18;minc[11]=16;
    for(int i=11;i>=2;i--)minc[i-1]=minc[i]-2*minc[i]/i;
 }
 unsigned char mult[16384]={};
 Shapes layer''')
 s=s.replace('next.insert(canonical(t));','''if(L==14 && i>=10){
       int h[7]={};int extra=0;
       for(int e:t){
          h[e%8]-=3;
          for(int f:squares[e])if(mult[f]++%2){
             h[f/2048]++; h[f/256%8]++;
          }
       }
       int needed=0,relax=0;
       for(int y:h)if(y>1){needed+=(y+1)/3;relax=max(relax,int(y%3!=1));}
       bool accept=needed-relax<=14-i;
       if(accept&&((i==12&&c+a==18)||(i==13&&c+a==20))){
           for(int e:t){
              int v=0;for(int f:squares[e])v+=mult[f]>=2;
              extra+=max(0,v-3);
              if(v+14-i<3)accept=false;
           }
           if(extra>6)accept=false;
       }
       for(int e:t)for(int f:squares[e])mult[f]=0;
       if(!accept)continue;
    }
    next.insert(canonical(t));''')
 sp.run(['g++','-O3','-march=native','-std=c++20','-I',str(P),'-x','c++','-','-o',t/'large'],input=s.encode(),check=True)
if __name__=='__main__':
 import sys
 build(Path(sys.argv[1]))
