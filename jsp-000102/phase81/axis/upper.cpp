#include "../../phase80/broad/geometry.hpp"
#include <fstream>
int main(int argc,char**argv){
 int L=atoi(argv[1]),target=atoi(argv[2]);
 geometry();
 int minc[16];minc[L]=target;
 for(int i=L;i>=2;i--)minc[i-1]=minc[i]-2*minc[i]/i;
 Shapes layer{{0}};
 for(int i=2;i<=L;i++){
  Shapes next;
  for(auto&s:layer){
   int used=0,c=0;unsigned char odd[16384]={},deg[256]={};
   for(int e:s){used|=endv(e);deg[e/8]++;deg[endv(e)]++;for(int f:squares[e]){c+=odd[f];odd[f]^=1;}}
   int k=popcount((unsigned)used);assert(used==(1<<k)-1);
   for(int z:all_edges){
    int x=z/8,y=endv(z),o=x>>k;
    if(o&(o+1))continue;
    if(z%8>=k&&z%8!=k+popcount((unsigned)o))continue;
    if(y>=128||deg[x]==4||deg[y]==4)continue;
    int a=0;for(int f:squares[z])a+=odd[f];
    if(c+a>target||c+a<minc[i]||a*i>2*(c+a)||binary_search(s.begin(),s.end(),z))continue;
    bool skip=0;
    for(int v:{x,y})if(deg[v]==3)for(int j=0;j<8;j++)if(deg[v^(1<<j)]==4&&!binary_search(s.begin(),s.end(),edge(v,j)))skip=1;
    if(skip)continue;
    for(int f:squares[z])odd[f]^=1;
    for(int e:s){
     int b=7;for(int f:squares[e])b-=odd[f];
     if(b<a){skip=1;break;}
    }
    for(int f:squares[z])odd[f]^=1;
    if(skip)continue;
    Shape t=s;t.push_back(z);next.insert(canonical(t));
   }
  }
  layer.swap(next);cerr<<i<<" "<<minc[i]<<" "<<layer.size()<<endl;
 }
 for(auto &s:layer){for(int e:s)cout<<e<<" ";cout<<"\n";}
}
