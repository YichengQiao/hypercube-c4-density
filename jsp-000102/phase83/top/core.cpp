// Find any 10-edge graph of maximum degree 4 and cancellation >=20.
#include "../../phase82/radius/symmetry.hpp"
int main(){
 geometry();int minc[11];minc[10]=20;
 for(int i=10;i>=2;i--)minc[i-1]=minc[i]-2*minc[i]/i;
 Shapes layer{{0}};
 for(int i=2;i<=10;i++){
  Shapes next;
  for(auto&s:layer){
   int c=0;unsigned char odd[16384]={},deg[256]={};
   for(int e:s){
    deg[e/8]++;deg[endv(e)]++;
    for(int f:squares[e]){c+=odd[f];odd[f]^=1;}
   }
   for(int z:all_edges){
    if(deg[z/8]==4||deg[endv(z)]==4||binary_search(s.begin(),s.end(),z))continue;
    int a=0;for(int f:squares[z])a+=odd[f];
    if(c+a<minc[i])continue;
    Shape t=s;t.push_back(z);next.insert(canonical(t));
   }
  }
  layer.swap(next);cout<<i<<" "<<minc[i]<<" "<<layer.size()<<endl;
 }
 assert(layer.empty());
}
