// Individual stars. Each input record is six direction words, orbit size, multiplicity.
#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdio>
#include <map>
#include <cstdint>
using Row=std::array<uint32_t,8>;
int main(){
  static_assert(std::endian::native==std::endian::little && sizeof(Row)==32);
  int cuts[64]={},alpha[32768]={};
  for(int mask=0;mask<64;++mask){
    int p=0;
    for(int i=0;i<6;++i)for(int j=0;j<i;++j)
      cuts[mask]|=((mask>>i)&(mask>>j)&1)<<p++;
  }
  for(int g=0;g<32768;++g)for(unsigned a=0;a<64;++a)
    if(!(g&cuts[a]))alpha[g]=std::max(alpha[g],std::popcount(a));
  Row q;
  std::map<std::array<int,3>,std::array<long long,2>> hist;
  while(fread(&q,1,32,stdin)==32){
    unsigned m[64]={};int e=0;
    for(int i=0;i<6;++i){
      e+=std::popcount(q[i]);unsigned lo=(1<<i)-1;
      for(int x=0;x<64;++x){
        int z=(x&lo)|((x>>1)&~lo);
        m[x]|=((q[i]>>z)&1)<<i;
      }
    }
    assert(e>=130 && e<=132);
    int n[3]={};
    for(int x=0;x<64;++x){
       int g=0,p=0;
       for(int i=0;i<6;++i)for(int j=0;j<i;++j)
         g|=((m[x^(1<<i)]>>j)&(m[x^(1<<j)]>>i)&1)<<p++;
       assert(!(g&cuts[m[x]]));
       int r=alpha[g]-std::popcount(m[x]);
       assert(0<=r && e+r<=132);++n[r];
    }
    auto &v=hist[{e,n[1],n[2]}];v[0]++;v[1]+=q[6];
  }
  for(const auto&[k,v]:hist)printf("%d %d %d %lld %lld\n",k[0],k[1],k[2],v[0],v[1]);
}
