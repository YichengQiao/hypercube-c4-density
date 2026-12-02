// Independent search: choose the moving graph and inverse axis map first.
// Threshold-45 matchings certify that an 85-position set induces at least two edges.
#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using U=uint64_t;
using Bank=std::array<U,7>;
using Signature=std::array<int,7>;
constexpr U masks[]={0x5555555555555555ULL,0x3333333333333333ULL,0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,0x0000ffff0000ffffULL,0x00000000ffffffffULL};
U exchange(U z,int d){if(d==6)return z;int k=1<<d;return (z&masks[d])<<k|((z>>k)&masks[d]);}
struct Threshold {
 // even and odd vertices identified by their six LSBs; dir6 does not change this index.
 Bank c;
 int low(bool backward){
  U x=0,y=0;
  for(int i=0;i<7;i++){int d=backward?6-i:i;U m=c[d]&~x&~exchange(y,d);x|=m;y|=exchange(m,d);}
  return std::popcount(x);
 }
 int match[64];U seen;
 bool path(int x){
  for(int d=0;d<7;d++)if(c[d]>>x&1){
   int y=(x^(1<<d))&63;U bit=U(1)<<y;if(seen&bit)continue;seen|=bit;
   if(match[y]<0||path(match[y])){match[y]=x;return true;}
  }
  return false;
 }
 int exact(){std::fill_n(match,64,-1);int n=0;for(int x=0;x<64 && n<45;x++){seen=0;if(path(x))n++;}return n;}
};
U packed(const Signature& s){U v=0;for(int k:s)v=(v<<6)|k;return v;}
int main(){
 int n,old;std::cin>>n>>old;std::vector<Bank> g(n);std::vector<Signature> count(n);
 std::unordered_map<U,std::vector<int>> index;
 for(int i=0;i<n;i++){for(int j=0;j<7;j++){std::cin>>g[i][j];count[i][j]=std::popcount(g[i][j]);}
  index[packed(count[i])].push_back(i);}
 Signature pm{0,1,2,3,4,5,6};long long tested[3]{},witness[3]{},refined[3]{},reverse[3]{};
 do{
  unsigned mv[64];
  for(unsigned v=0;v<64;v++){int actual=v|((std::popcount(v)&1)<<6);mv[v]=0;
   for(int i=0;i<7;i++)mv[v]|=((actual>>pm[i])&1)<<i;mv[v]&=63;}
  for(int b=0;b<n;b++){
   Signature required;for(int i=0;i<7;i++)required[i]=85-count[b][pm[i]];
   U base=packed(required);std::vector<std::pair<int,int>> targets;
   for(int h=0;h<7;h++){
    U k=base+(U(3)<<(6*(6-h)));auto got=index.find(k);
    if(got!=index.end())for(int a:got->second)if(a<=b)targets.push_back({a,h});
   }
   if(targets.empty())continue;
   // Tables indexed by literal 0..127 translation (same bottom coordinate convention).
   std::array<Bank,128> bank{};
   for(int d=0;d<7;d++){
    U original=g[b][pm[d]];
    while(original){int v=std::countr_zero(original);original&=original-1;bank[0][d]|=U(1)<<mv[v];}
    bank[64][d]=exchange(bank[0][d],d);
    for(int q=1;q<64;q++){int l=std::countr_zero((unsigned)q),a=q^(1<<l);
     bank[q][d]=exchange(bank[64+a][d],l);bank[64+q][d]=exchange(bank[a][d],l);}
   }
   for(auto [a,h]:targets){
    int k=(a>=old)+(b>=old);tested[k]+=128;
    for(int shift=0;shift<128;shift++){
     Threshold m;for(int i=0;i<7;i++)m.c[i]=g[a][i]&bank[shift][i];
     if(m.low(true)>=45)continue;
     reverse[k]++;if(m.low(false)>=45)continue;
     refined[k]++;int v=m.exact();if(v<45){witness[k]++;std::cout<<"critical "<<a<<" "<<b<<" "<<h<<" "<<shift<<" "<<v;
      for(int j=0;j<7;j++)std::cout<<" "<<(std::find(pm.begin(),pm.end(),j)-pm.begin());std::cout<<"\n";}
    }
   }
  }
 }while(std::next_permutation(pm.begin(),pm.end()));
 for(int k=0;k<3;k++)std::cout<<"total "<<k<<" "<<tested[k]<<" "<<reverse[k]<<" "<<refined[k]<<" "<<witness[k]<<"\n";
}
