#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
using A=array<int,16>;using V=vector<unsigned char>;
struct M {int id,c;A pos;};
struct P {int s;array<M,8> cells;};
vector<V> sc;map<pair<int,int>,V> cache2;
unsigned compress(unsigned x,unsigned mask){
 unsigned a=0,i=0;while(mask){unsigned bit=mask&-mask;if(x&bit)a|=1u<<i;mask^=bit;i++;}return a;
}
const V& priceProjection(const M& m,int mask){
    auto [a,f]=cache2.try_emplace({m.id,mask});auto&v=a->second;
    if(!f)return v;v.resize(1<<popcount(unsigned(mask)));

    array<unsigned,256> lo{},hi{};
    for(int b=0;b<256;b++){lo[b]=compress(b,mask&255);hi[b]=compress(b,mask>>8)<<popcount(unsigned(mask&255));}
    const auto&s=sc[m.id];
    for(int j=0;j<65536;j++)v[lo[j&255]|hi[j>>8]]=max(v[lo[j&255]|hi[j>>8]],s[j]);
    return v;
}
int charge(const M& a,const M& b){
 int sa=0,sb=0;array<int,8> labels{};int k=0;
 for(int i=0;i<16;i++)for(int j=0;j<16;j++)if(a.pos[i]==b.pos[j]){
     sa|=1<<i;sb|=1<<j;labels[k++]=j;
 }
 if(!k)return 0;assert(k<=8);
 auto&A1=priceProjection(a,sa);auto&B=priceProjection(b,sb);
 int best=0;array<int,256> image{};
 for(int v=0;v<(1<<k);v++){
   if(v){int l=countr_zero(unsigned(v)),r=popcount(unsigned(sb&((1<<labels[l])-1)));image[v]=image[v&(v-1)]|(1<<r);}
   best=max(best,int(A1[v])+B[image[v]]);
 }
 return a.c+b.c-best;
}
int main(int argc,char**argv){
 FILE*f=fopen(argv[1],"rb");assert(f);int nk;scanf("%d",&nk);sc.resize(nk);for(auto&t:sc){t.resize(65536);assert(fread(t.data(),1,t.size(),f)==t.size());}fclose(f);
 int n;scanf("%d",&n);while(n--){int id,nc;scanf("%d%d",&id,&nc);vector<P> cs(nc);
 for(auto&r:cs){scanf("%d",&r.s);for(auto&m:r.cells){scanf("%d%d",&m.id,&m.c);for(auto&x:m.pos)scanf("%d",&x);}}
 int closest=-1000,fullRefund=0;for(int i=0;i<nc;i++)for(int j=i+1;j<nc;j++){
     const auto&a=cs[i];const auto&b=cs[j];int c[8][8];for(int u=0;u<8;u++)for(int v=0;v<8;v++)c[u][v]=charge(a.cells[u],b.cells[v]);
     array<int,256>dp{};for(unsigned m=1;m<256;m++){int u=popcount(m)-1;for(unsigned z=m;z;z&=z-1){int v=countr_zero(z);dp[m]=max(dp[m],dp[m^(1<<v)]+c[u][v]);}}
     closest=max(closest,dp[255]-a.s-b.s);fullRefund=max(fullRefund,dp[255]);
 }
 printf("%d %d %d\n",id,closest,fullRefund);
 }
}
