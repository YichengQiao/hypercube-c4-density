// Generate all size-eight candidates meeting an entire square shore.
#include "../../phase82/radius/symmetry.hpp"
int main(){
 geometry();Shapes candidates;
 Shape rim;
 for(int v=0;v<4;v++)for(int d=2;d<7;d++)rim.push_back(edge(v,d));
 unsigned char bits[16384]={};
 for(unsigned m=1;m<(1u<<20);m++){
     if(popcount(m)!=8)continue;
     Shape w;int c=0;
     for(int i=0;i<20;i++)if((m>>i)&1){
         w.push_back(rim[i]);
         for(int f:squares[rim[i]]){c+=bits[f];bits[f]^=1;}
     }
     for(int e:w)for(int f:squares[e])bits[f]=0;
     if(c==7)candidates.insert(canonical(w));
 }
 for(auto &w:candidates){for(int e:w) cout<<e<<" ";cout<<"\n";}
}
