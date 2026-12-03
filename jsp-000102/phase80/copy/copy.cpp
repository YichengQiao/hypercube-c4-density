#include "../../phase80/broad/geometry.hpp"
int main(){
 geometry();
 int b[12];
 long tab[4][3]={};
 Shapes words[4];
 while(cin>>b[0]){
  for(int i=1;i<12;i++)cin>>b[i];
  Shape w;int cnt[16384]={},delta[8]={},deg[256]={};
  auto flip=[&](int e){
   for(int f:squares[e]){
    int d=(cnt[f]^=1)?1:-1;
    delta[f/256%8]+=d;delta[f/2048]+=d;
   }
  };
  for(int e:b){
   e+=1024;w.push_back(e);flip(e);++deg[e/8];++deg[endv(e)];
  }
  int defects=accumulate(delta,delta+8,0)/2-12;
  if(defects<26||defects>32)continue;
  int t=(32-defects)/2;tab[t][0]++;
  auto positive=[&](int e){
   for(int f:squares[e])if(!cnt[f])return true;
   return false;
  };
  auto test=[&](){
   assert(delta[7]==9);
   if(accumulate(delta,delta+8,0)!=106||*min_element(delta,delta+8)!=9)return;
   tab[t][1]++;
   for(int e:w)if(!positive(e))return;
   for(int x=128;x<256;x++)if(deg[x]==4)
     for(int i=0;i<8;i++)if(!positive(edge(x,i)))return;
   tab[t][2]++;
   words[t].insert(canonical(w));
  };
  for(int i=0;i<12;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
   for(int z:{i,j,k}){flip(b[z]);w.push_back(b[z]);}
   test();
   for(int z:{i,j,k}){flip(b[z]);w.pop_back();}
  }
 }
 for(int t=0;t<4;t++){
  cerr<<12+2*t; for(long n:tab[t])cerr<<" "<<n;cerr<<" "<<words[t].size()<<"\n";
  for(auto&s:words[t]){for(int e:s)cout<<e<<" ";cout<<"\n";}
 }
}
