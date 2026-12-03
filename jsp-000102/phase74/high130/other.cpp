#include<bits/stdc++.h>
using namespace std;
using U=unsigned;using W=uint64_t;using G=array<U,6>;using V=array<int,6>;
struct Work{G a,b;W s;};
int seat(int v){return (v&31)+(1-(popcount(U(v))%2))*32;}
G normalize(G w,bool far){
 G z={};for(int d=0;d<6;d++)for(U x=0;x<64;x++)if(popcount(x)&1){
    U k=far?((x^(1u<<d))>>1):((x% (1u<<d)) + (x>>(d+1)<<d));
    if(w[d]>>k&1)z[d]|=1u<<(x&31);
 }
 for(int d=0;d<6;d++)assert(popcount(w[d])==popcount(z[d]));return z;
}
struct Data2{vector<G>v;vector<pair<int,int>>pairs;vector<W>core;V quota;
 Data2(const char*f){
    ifstream fp(f,ios::binary);assert(fp);fp.read((char*)quota.data(),24);
    auto get=[&](){int k;fp.read((char*)&k,4);assert(fp);return k;};
    int n=get();for(int i=0;i<n;i++){
       G g;fp.read((char*)g.data(),24);v.push_back(normalize(g,true));
       for(int j=get();j;--j)pairs.emplace_back(i,get());
    }
    for(auto [i,j]:pairs)for(int d=0;d<6;d++)assert(popcount(v[i][d])+popcount(v[j][d])==85-quota[d]);
    core.resize(pairs.size());
 }
};
struct Graph{
 U a[32]={};
 Graph(G f,G g){
   for(int d=0;d<6;++d){
      U s=(1u<<d)%32;
      for(U v=f[d]&g[d];v;v&=v-1){int x=countr_zero(v);a[x]|=1u<<(x^s);}
   }
 }
 W expose(W mask=~0ull,int t=0)const{
   U l=mask,r=mask>>32,visited;int inv[32];
   auto pick=[](U w){return 31-countl_zero(w);};
   auto aug=[&](auto&self,int x)->bool{
      if(U w=a[x]&r){int y=pick(w);inv[y]=x;r&=~(1u<<y);return true;}
      while(U w=a[x]&~visited){
         int y=pick(w);visited|=1u<<y;
         if(self(self,inv[y])){inv[y]=x;return true;}
      }
      return false;
   };
   for(int i=31;i>=0;i--){
      int j=i^t;if(!(l>>j&1))continue;
      if(U w=a[j]&r){int y=pick(w);inv[y]=j;r&=~(1u<<y);l^=1u<<j;}
   }
   for(U z=l;z;z&=z-1){
      int i=countr_zero(z);visited=~U(mask>>32);if(aug(aug,i))l^=1u<<i;
   }
   return W(l)|(W(r)<<32);
 }
 int cost(W skip)const{return (64-popcount(skip)-popcount(expose(~skip)))/2;}
};
long checks[5]{};
int prove(Work a,G f,G g){
 Graph x(a.a,f),y(a.b,g);
 W s=x.expose(),t=y.expose();
 int z=64-(popcount(s)+popcount(t))/2;if(z>=44)return 0;
 Graph c(f,g);
 auto works=[&](W u){return popcount(u)+z+c.cost(u)>70;};
 if(works(s&t&a.s))return 1;
 for(int j=1;j<32;j++){
    W h=x.expose(~0ull,j),k=y.expose(~0ull,j);
    if(works(a.s&h&k)||works(a.s&s&k)||works(a.s&h&t))return 2;
 }
 for(int h=0;h<32;h++){
    W use=0;int best=z+c.cost(0);
    for(int j=0;j<64;j++){
       int i=(h*11+j*(2*h+1))%64;
       if(!(a.s>>i&1))continue;W m=use|(1ull<<i);
       int now=x.cost(m)+y.cost(m)+c.cost(m)+popcount(m);
       if(now>70)return 3;
       if(now>best||(now==best&&h>=8)){best=now;use=m;}
    }
 }
 return 4;
}
#ifdef FAR_GPU
#include "card.h"
#endif
int main(int ac,char**av){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 Data2 db(av[1]);vector<Work>w;long start=0;int limit=ac>=4?atoi(av[3]):256;
#ifdef FAR_GPU
 Card card(db,av[2]);
#endif
 auto run=[&](){
    vector<pair<int,int>>left;
    auto check=[&](int i,int j){
       auto [l,r]=db.pairs[j];
       int n=prove(w[i],db.v[l],db.v[r]);++checks[n];if(n==4)left.emplace_back(i,j);
    };
#ifdef FAR_GPU
    card.pass(w,check);
#else
    for(int i=0;i<int(w.size());i++)for(int j=0;j<int(db.pairs.size());j++)check(i,j);
#endif
    sort(left.begin(),left.end());for(auto [i,j]:left)cout<<start+i<<" "<<j<<"\n";
    start+=w.size();w.clear();
 };
 W h;
 while(cin>>h){
   Work v{};for(int x=0;x<64;x++)if(!(h>>x&1))v.s|=1ull<<seat(x);
   for(auto*o:{&v.a,&v.b}){G g;for(auto&z:g)cin>>z;*o=normalize(g,false);}
   V q;for(int&i:q)cin>>i;assert(popcount(v.s)==51&&cin&&q==db.quota);
   w.push_back(v);if(int(w.size())==limit)run();
 }
 if(w.size())run();assert(cin.eof()&&cout);cerr<<start<<" "<<db.pairs.size();
 for(long x:checks)cerr<<" "<<x;cerr<<endl;
}
