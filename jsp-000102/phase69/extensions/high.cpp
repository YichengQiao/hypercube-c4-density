// Index the complete 131/132 census by the actual five-cube on a specified boundary.
#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;using W=__uint128_t;
struct Hash{size_t operator()(W x)const {return uint64_t(x)^(uint64_t(x>>64)*0x9e3779b97f4a7c15ull);}};
int main(){
 vector<pair<int,int>> edges;
 for(int x=0;x<32;x++)for(int y=x+1;y<32;y++)if(popcount(unsigned(x^y))==1)edges.emplace_back(x,y);
 W op[5][10][256]{};
 for(int i=0;i<5;i++)for(int k=0;k<80;k++){
   auto move=[&](int x){return i==4?x^1:((x>>i^x>>(i+1))&1)?x^(3<<i):x;};
   auto [x,y]=edges[k];x=move(x);y=move(y);if(x>y)swap(x,y);
   auto id=find(edges.begin(),edges.end(),make_pair(x,y))-edges.begin();assert(id<80);
   for(int v=0;v<256;v++)if(v>>(k%8)&1)op[i][k/8][v]|=W(1)<<id;
 }
 int n;cin>>n;vector<int> prices,reps;unordered_map<W,int,Hash> orb;
 for(int j=0;j<n;j++){
   uint64_t a,b;cin>>a>>b;W w=a|(W(b)<<64);auto it=orb.find(w);
   if(it!=orb.end()){reps.push_back(it->second);continue;}
   int rank=prices.size();reps.push_back(rank);prices.push_back(130);orb[w]=rank;vector<W> q{w};
   for(size_t t=0;t<q.size();t++)for(int i=0;i<5;i++){
     W m=q[t],v=0;for(int z=0;z<10;z++,m>>=8)v|=op[i][z][(unsigned)m&255];
     if(orb.emplace(v,rank).second)q.push_back(v);
   }
 }
 // Dense graph input uses one unsigned 32-bit column per physical direction.
 int num;cin>>num;
 while(num--){int nedge;array<uint32_t,6> cols;cin>>nedge;for(auto& z:cols)cin>>z;
   for(int j=0;j<6;j++)for(int s=0;s<2;s++){
     auto lift=[&](int x){int lo=(1<<j)-1;return (x&lo)|((x&~lo)<<1)|(s<<j);};
     W v=0;
     for(int z=0;z<80;z++){
       int x=lift(edges[z].first),y=lift(edges[z].second),d=countr_zero(unsigned(x^y));int lo=(1<<d)-1;
       int id=(x&lo)|((x>>(d+1))<<d);if(cols[d]>>id&1)v|=W(1)<<z;
     }
     auto it=orb.find(v);if(it!=orb.end())prices[it->second]=max(prices[it->second],nedge);
   }
 }
 for(auto k:reps)cout<<prices[k]<<'\n';
 cerr<<prices.size()<<" five-cube orbits, "<<orb.size()<<" labelled images\n";
}
