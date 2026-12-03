#include "../../phase80/broad/geometry.hpp"
int main(){
 geometry(); Shape u(12); Shapes out; long all=0,trials=0,hits=0;
 while(cin>>u[0]){
  for(int i=1;i<12;i++)cin>>u[i];
  all++;bool odd[16384]={};int v[8]={},n[8][2]={},ax[8]={};
  for(int e:u){
   ax[e%8]++;
   for(int a=0;a<8;a++)if(a!=e%8)n[a][e/8>>a&1]++;
   for(int f:squares[e]){
    int d=(odd[f]^=true)?1:-1;
    v[f/2048]+=d;v[f/256%8]+=d;
   }
  }
  if(accumulate(v,v+8,0)!=84)continue;
  for(int m=1;m<256;m++)if(popcount(unsigned(m))==3){
   int ones=0,zero=0;bool ok=true;
   Shape a;
   for(int i=0;i<8;i++)if(m>>i&1){
    if(v[i]!=12||min(n[i][0],n[i][1])!=0){ok=false;break;}
    assert(n[i][0]+n[i][1]>0);
    a.push_back(i);zero+=ax[i]==0;ones|=int(!n[i][1])<<i;
   }
   if(!ok||!zero)continue;
   vector<Shape> ex(3);
   for(int j=0;j<3;j++){
    int b=a[j];
    for(int e:all_edges){
     if((m>> (e%8)&1)||((m & (e/8 ^ ones))!=(m^(1<<b))))continue;
     int h=0;for(int f:squares[e])h+=odd[f];
     if(h==1)ex[j].push_back(e);
    }
   }
   for(int x:ex[0])for(int y:ex[1])for(int z:ex[2]){
    trials++;bool good=true;
    for(int i=0;i<8;i++)if(!(m>>i&1)){
     int t=v[i]+3+4*((x%8==i)+(y%8==i)+(z%8==i));
     if(t<5){good=false;break;}
    }
    if(!good)continue;
    hits++;Shape w=u;for(int e:{x,y,z})w.push_back(e);
    out.insert(canonical(w));
   }
  }
 }
 cerr<<all<<" "<<trials<<" "<<hits<<" "<<out.size()<<endl;
 for(auto&w:out){for(int e:w)cout<<e<<" ";cout<<"\n";}
}
