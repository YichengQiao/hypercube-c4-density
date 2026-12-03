struct Pl{Graph g;};
int main(){
 gr.resize(2);
 auto mask=[](unsigned u){return (u&7)|((u&56)<<13);};
 int passed=0;
 for(int z=0;z<512;z++){
     Graph a{};for(int i=0;i<3;i++)a[i]=(z>>(3*i))&7;gr[0]=gr[1]=a;Link l(0,1);
     for(int t=0;t<64;t++){
          int n=-1;U inter=-1u;
          for(int x=0;x<64;x++){
              if((x&t)!=x)continue;
              bool valid=true;
              for(int i=0;i<3;i++)if(x>>i&1)if((x>>3)&a[i])valid=false;
              if(!valid)continue;
              int len=popcount(U(x));if(len>n)n=len,inter=-1u;
              if(len==n)inter&=mask(x);
          }
          auto f=l.match(~mask(t));
          assert(f.cap==n && f.force==inter);passed++;
     }
 }
 int pos=0,neg=0;
 mt19937 random(6985);
 for(int r=0;r<128;r++){
    // 16 Boolean variables, one at each of two sites in each of eight strips.
    Graph far[4]{};Pl near[4]{};U link[4],raw[4];
    Pl *ch[4];int X[4]={0,2,0,1},Y[4]={1,3,2,3},m=4,count,limit=1000000;
    for(int j=0;j<4;j++){
       ch[j]=&near[j];far[j][0]=random()&1;ch[j]->g[0]=random()&1;
       raw[j]=random()&3;link[j]=(raw[j]&1)|((raw[j]&2)<<15);
    }
    bool yes[9][5][5]={};
    for(U W=0;W<65536;W++){
       U s[8];for(int j=0;j<8;j++)s[j]=W>>(2*j)&3;
       if(s[4]&s[5]&s[6]&s[7])continue;
       bool good=true;
       for(int j=0;j<4&&good;j++){
          if((s[j]==3&&far[j][0]&&near[j].g[0]) ||
             (s[4+j]==3&&near[X[j]].g[0]&&near[Y[j]].g[0]) ||
             (s[4+j]&s[X[j]]&s[Y[j]]&raw[j]))good=false;
       }
       if(good)yes[popcount(W&255)][popcount(W&3840)][popcount(W&61440)]=true;
    }
    for(int a=0;a<=8;a++)for(int b0=0;b0<=4;b0++)for(int b1=0;b1<=4;b1++){
       count=0;
#include "ctrl.inc"
       bool ans=complete();assert(count<=limit && ans==yes[a][b0][b1]);
       if(ans)pos++;else neg++;
    }
 }
 cout<<passed<<" "<<pos<<" "<<neg<<endl;
}
