#define FINISH
#include "partners.cpp"
using A=array<U,32>;
#include "match.h"
struct Data2{vector<G>v;vector<pair<int,int>>pairs;vector<W>core;
 Data2(const char*file){
  ifstream f(file,ios::binary);assert(f);
  int n;f.read((char*)&quota,24);f.read((char*)&n,4);
  for(int i=0;i<n;i++){
      int k;G g;f.read((char*)&g,24);v.push_back(g);
      f.read((char*)&k,4);while(k--){int j;f.read((char*)&j,4);pairs.emplace_back(i,j);}
  }assert(f);
  array<long,28> freq{};long sites=0;
  for(auto [i,j]:pairs){
     for(int d=0;d<6;d++)assert(quota[d]+popcount(v[i][d])+popcount(v[j][d])==85);
     G g=common(v[i],v[j]);A a={};for(int d=0;d<6;d++)for(U u=g[d];u;u&=u-1){int x=countr_zero(u);a[x]|=1u<<(x^((1<<d)>>1));}
     Match sol(a);assert(sol.n<=27);
     W w=sol.n==27?sol.core(a):0;
     freq[sol.n]++;core.push_back(w);sites+=popcount(w);
  }
  cerr<<pairs.size()<<" "<<sites;for(int i=0;i<=27;i++)if(freq[i])cerr<<" "<<i<<":"<<freq[i];cerr<<endl;
 }
};
struct Work{G g[2];W heavy;};
// Match an arbitrary collection of common ordinary and mandatory heavy edges.
bool exact(G x,G y,W rung){
   W a[64]={};for(int d=0;d<6;d++){
      int k=(1<<d)>>1;
      for(U u=x[d];u;u&=u-1){int i=countr_zero(u);a[i]|=1ull<<(k^i);}
      for(U u=y[d];u;u&=u-1){int i=countr_zero(u);a[32+(i^k)]|=1ull<<(32+i);}
   }
   for(;rung;rung&=rung-1){int x=countr_zero(rung);a[x]|=1ull<<(x^32);}
   W right=~0ull,left=right;int mate[64];
   for(int i=0;i<64;i++)if(W u=a[i]&right){
       int j=countr_zero(u);mate[j]=i;right^=1ull<<j;left^=1ull<<i;
   }
   W seen=0;
   auto aug=[&](auto&self,int i)->bool{
       if(W u=right&a[i]){int j=countr_zero(u);mate[j]=i;right^=1ull<<j;return true;}
       while(W u=a[i]&~seen){int j=countr_zero(u);seen|=1ull<<j;if(self(self,mate[j])){mate[j]=i;return true;}}
       return false;
   };
   while(popcount(right)>=21&&left){
       int k=countr_zero(left);left&=left-1;seen=0;aug(aug,k);
   }
   return popcount(right)<=20;
}
long ct[7];
bool test(const Work&a,G f,G g,W force){
   G x=common(a.g[0],f),y=common(a.g[1],g);
   ct[0]++;
   if(exact(x,y,force&a.heavy))return false;
   ct[1]++;
   auto s=compute(x,x),t=compute(y,y);
   W match=s.free&t.free&a.heavy;
   if(s.count+t.count+popcount(match)+compute(f,g,~match).count>70)return false;
   ct[2]++;
   return true;
}
#ifdef FAR_GPU
#include "card.h"
#endif
int main(int ac,char**av){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 Data2 db(av[1]);long n=0;vector<Work> batch;int batchsize=ac>=4?atoi(av[3]):256;
#ifdef FAR_GPU
 Card card(db,av[2]);
#endif
 auto run=[&](){
     vector<pair<int,int>>tail;
     auto examine=[&](int i,int j){
       auto [l,r]=db.pairs[j];
       if(test(batch[i],db.v[l],db.v[r],db.core[j]))tail.push_back({i,j});
     };
#ifdef FAR_GPU
     card.pass(batch,examine);
#else
     for(int i=0;i<int(batch.size());i++)for(int j=0;j<int(db.pairs.size());j++)examine(i,j);
#endif
     sort(tail.begin(),tail.end());for(auto [i,j]:tail)cout<<n+i<<" "<<j<<"\n";
     n+=batch.size();batch.clear();
 };
 W holes;
 while(cin>>holes){
    assert(popcount(holes)==13);Work a{};
    for(auto&g:a.g){for(U&x:g)cin>>x;g=unpack(g);}
    S q;for(int&i:q)cin>>i;assert(cin&&q==quota);
    for(int i=0;i<64;i++)if(!(holes>>i&1))a.heavy|=1ull<<seat(i);
    batch.push_back(a);if(batch.size()==size_t(batchsize))run();
 }
 if(batch.size())run();
 assert(cin.eof()&&cout);cerr<<n;for(long i:ct)cerr<<" "<<i;cerr<<endl;
}
