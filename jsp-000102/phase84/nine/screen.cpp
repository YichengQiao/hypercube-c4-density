// Positive cancellation loss in the word and all ties at a single site.
#include "../../phase82/radius/symmetry.hpp"
int main(){
 geometry();int w[15];
 while(cin>>w[0]){
  for(int j=1;j<15;j++)cin>>w[j];
  unsigned char p[16384]={};int star[256]={};int n=0;
  for(int e:w){
   star[e/8]++;star[endv(e)]++;
   for(int f:squares[e]){n+=1-2*p[f]; p[f]^=1;}
  }
  assert(n==55);
  auto lost=[&](int e){for(int f:squares[e])if(!p[f])return false;return true;};
  int flag=2;
  for(int e:w)if(lost(e))flag=0;
  if(flag==2)for(int x=0;x<256;x++)if(star[x]==4)
      for(int d=0;d<8;d++)if(lost(edge(x,d)))flag=1;
  cout<<flag<<"\n";
 }
}
