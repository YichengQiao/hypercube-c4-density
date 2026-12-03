#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <map>
#include <vector>
using namespace std;
using Matrix=array<array<short,15>,15>;
struct Entry{int pos,neg,cap;};
map<pair<int,int>,vector<Entry>> cache;
vector<vector<int>> price;
const vector<Entry>& table(int k,int side){
 auto id=make_pair(k,side);auto &vs=cache[id];if(!vs.empty())return vs;
 Matrix best;for(auto& r:best)r.fill(-1);
 for(unsigned x=0;x<price[k].size();x++){
  int l=popcount(x&unsigned(side)),r=popcount(x&~unsigned(side));
  if(l<=14&&r<=14)best[l][r]=max<short>(best[l][r],price[k][x]);
 }
 for(int l=0;l<=14;l++)for(int r=0;l+r<=14;r++)if(best[l][r]>=0)vs.push_back({l,r,best[l][r]});
 return vs;
}
struct Cell{int key;vector<int> sites;};
struct Part{int need;vector<Cell> cs;};
vector<Part> readparts(){
 int n;assert(scanf("%d",&n)==1);vector<Part> ps(n);
 for(auto&p:ps){int m;assert(scanf("%d%d",&p.need,&m)==2);p.cs.resize(m);
  for(auto&c:p.cs){int d;assert(scanf("%d%d",&c.key,&d)==2);c.sites.resize(d);for(auto&x:c.sites)assert(scanf("%d",&x)==1);}
 }return ps;
}
int check(const Part&p,int a,int open){
 Matrix dp;for(auto&r:dp)r.fill(-10000);dp[0][0]=0;
 for(const auto&c:p.cs){
  int side=0;for(unsigned j=0;j<c.sites.size();j++)if(popcount(unsigned(c.sites[j]&a))%2)side|=1<<j;
  auto &options=table(c.key,side);Matrix nd;for(auto&r:nd)r.fill(-10000);
  for(auto q:options)for(int i=q.pos;i<=14-q.neg;i++)for(int j=q.neg;i+j<=14;j++)
     nd[i][j]=max<short>(nd[i][j],dp[i-q.pos][j-q.neg]+q.cap);
  dp=nd;
 }
 for(int i=0;i<=14;i++)if(dp[i][14-i]<p.need)open&=~(1<<i);
 return open;
}
int main(){
 int n;assert(scanf("%d",&n)==1);price.resize(n);
 for(auto&r:price){int d;assert(scanf("%d",&d)==1);r.resize(d);for(int &x:r)assert(scanf("%d",&x)==1);}
 int id;
 array<int,64> base;base.fill((1<<15)-1);
 while(scanf("%d",&id)==1){
  auto rows=readparts();
  for(int a=1;a<64;a++){int mask=base[a];for(auto&p:rows)mask=check(p,a,mask);
   if(id<0)base[a]=mask;
   printf("%d %d %d\n",id,a,mask);
  }
 }
}
