// For a supplied twelve-site set, maximize exactly over every signed spin vector
// on the holes (global sign normalized), then over all 52 exterior spins.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
using U=uint64_t;
int main(int argc,char**argv){
 bool emit=argc>1;U H;
 while(cin>>H){
  array<int,12> xs{};int n=0;for(int x=0;x<64;x++)if(H>>x&1)xs[n++]=x;
  if(n!=12)return 2;
  int v[64]={};int weight[64][6];
  for(int x=0;x<64;x++)for(int d=0;d<6;d++)weight[x][d]=popcount(unsigned(x&((1<<d)-1)))&1?-1:1;
  for(auto x:xs)for(int d=0;d<6;d++)v[x^(1<<d)]+=weight[x][d];
  int opt=0,inner=0;uint64_t candidates=0;U spins=H;
  for(int no=0;no<(1<<11);no++){
   if(no){int x=xs[countr_zero((unsigned)no)];spins^=1ULL<<x;int ds=spins>>x&1?2:-2;
      for(int d=0;d<6;d++)v[x^(1<<d)]+=ds*weight[x][d];}
   int val=0;U ties=0,up=spins;
   for(int x=0;x<64;x++)if(!(H>>x&1)){
     val+=abs(v[x]);if(v[x]==0)ties|=1ULL<<x;else if(v[x]>0)up|=1ULL<<x;
   }
   opt=max(opt,val);
   if(val>=54){inner++;candidates+=1ULL<<popcount(ties);}
   if(emit&&val==54){
     U s=ties;
     while(true){
       cout<<12<<" "<<54<<" "<<H<<" "<<spins<<" "<<(up|s)<<" "<<ties<<"\n";
       if(s==0)break;s=(s-1)&ties;
     }
   }
  }
  if(!emit)cout<<H<<" "<<opt<<" "<<inner<<" "<<candidates<<"\n";
 }
}
