#define main other
#include "../../phase73/min37/independent.cpp"
#undef main
#include "../near129/filter.h"

using R=array<int,5>;
R spectrum(G g){R w;for(int i=0;i<5;i++)w[i]=popcount(g[i]);return w;}
struct Force{G need{};W must=0;int n=0;};
Force required(G g){
   auto edge=[&](int i,int x){return g[i]>>slot(x,i)&1;};
   Force f;
   for(int i=0;i<6;i++)for(int z=0;z<32;z++)if(!(g[i]>>z&1)){
      int x=point(z,i),y=x^(1<<i);bool blocked=false;
      for(int j=0;j<6&&!blocked;j++)if(i!=j)blocked=edge(j,x)&&edge(j,y)&&edge(i,x^(1<<j));
      if(!blocked){
        assert(i<5);f.need[i]|=1u<<z;f.must|=(1ull<<x)|(1ull<<y);++f.n;
      }
   }
   return f;
}
int evaluate(Adj x, const Adj&y,W must){
  unsigned l=0,r=0,excl=0,excr=0;
  for(W v=must;v;v&=v-1){int k=countr_zero(v);if(popcount(unsigned(k))&1)l|=1u<<(k&31);else r|=1u<<(k&31);}
  for(int i=0;i<32;i++){
    x[i]&=y[i];if(x[i]&r)excl|=1u<<i;if(l>>i&1)excr|=x[i];
  }
  if(excr&r)return -1;
  int m=popcount(excl)+popcount(excr);
  unsigned fl=~(excl|l),fr=~(excr|r),todo=0,seen;int link[32];
  for(unsigned v=fl;v;v&=v-1){
    int i=countr_zero(v);x[i]&=~(excr|r);
    unsigned w=fr&x[i];
    if(!w)todo|=1u<<i;
    else{int k=countr_zero(w);fr^=1u<<k;link[k]=i;++m;}
  }
  if(m>27)return -1;
  auto aug=[&](auto&self,int i)->bool{
    if(unsigned w=x[i]&fr){int k=countr_zero(w);fr^=1u<<k;link[k]=i;return true;}
    while(unsigned w=x[i]&~seen){
      int k=countr_zero(w);seen|=1u<<k;
      if(self(self,link[k])){link[k]=i;return true;}
    }
    return false;
  };
  for(unsigned v=todo;v;v&=v-1){seen=0;if(aug(aug,countr_zero(v))&&++m>27)return -1;}
  return 64-m;
}
#ifndef SCAN
int main(int ac,char**av){
 int row=atoi(av[1]),stride=atoi(av[2]);assert(stride>0);
 array<int,6> p={0,1,2,3,4,5};do{for(int t=0;t<64;t++)T.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()-1));
 size_t n;cin>>n;assert(n==40756);map<R,vector<G>>high;
 map<int,int> counts;
 for(int k=0;k<n;k++){
   G g=mark(cin,25,130);unsigned orb;cin>>orb;
   ++counts[required(g).n];
   high[spectrum(g)].push_back(g);
 }
 for(auto[k,s]:counts)cerr<<k<<":"<<s<<" ";cerr<<endl;
 cin>>n;assert(n==421);vector<pair<G,unsigned>>base;
 while(n--){G g=mark(cin,26,130);unsigned orb;cin>>orb;assert(required(g).n==0);base.emplace_back(g,orb);}
 cin>>n;assert(n==9);map<R,int>wanted;
 for(int k=0;k<n;k++){R r;for(int&i:r)cin>>i;if(k==row||row<0)wanted.emplace(r,k);}
 // Avoid storing a low orientation unless it occurs in an eligible spectrum.
 map<R,map<R,int>>pairs;
 for(auto [g,orb]:base){
    R b=spectrum(g);sort(b.begin(),b.end());do{
        if(pairs.count(b))continue;
        auto&out=pairs[b];
        for(auto &[a,gs]:high){
           R q=b;for(int d=0;d<5;d++)q[d]+=a[d];
           sort(q.begin(),q.end());if(wanted.count(q))out[a]=wanted.at(q);
        }
    }while(next_permutation(b.begin(),b.end()));
 }
 map<R,vector<G>> bank;
 for(auto[g,orb]:base){
    set<G> choices;for(auto &f:T)choices.insert(f.push(g));
    assert(orb==6*choices.size());
    for(auto a:choices)if(!pairs[spectrum(a)].empty())bank[spectrum(a)].push_back(a);
 }
 array<array<long,10>,9>stats{};
 // Operate on small blocks of low shapes to fit in cache.
 for(auto &[b,lows]:bank){
   struct Job {Stage t;Force f;int id;};
   vector<Job>work;
   for(auto [a,id]:pairs[b]){
      auto&list=high.at(a);stats[id][0]+=list.size()*lows.size();
      for(size_t i=0;i<list.size();i+=stride){
          G g=list[i];work.push_back({Stage(g,adj(g)),required(g),id});
      }
   }
   for(size_t start=0;start<lows.size();start+=2048){
      vector<Stage>rows;
      for(int j=start;j<min(start+2048,lows.size());j++)rows.emplace_back(lows[j],adj(lows[j]));
      for(auto &job:work){
        auto &cnt=stats[job.id];cnt[1]+=rows.size();
        for(auto& g:rows){
            unsigned bad=0;for(int i=0;i<5;i++)bad|=job.f.need[i]&~g.raw[i];
            if(bad)continue;
            cnt[2]++; if(impossible(g,job.t))continue;
            cnt[3]++;int m=evaluate(g.next,job.t.next,job.f.must);
            if(m>=37){
               assert(m<=39);cnt[4+m-37]++;
               if(job.f.n)cnt[7+m-37]++;
            }
        }
      }
   }
 }
 for(auto &v:stats){for(auto k:v)cout<<k<<" ";cout<<"\n";}
}

#endif
