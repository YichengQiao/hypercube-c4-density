#include<bits/stdc++.h>
using namespace std;
using B=__uint128_t;
using S=array<int,6>;
using Q=array<B,7>;
using E=vector<pair<int,int>>;
int pop(B w){return __builtin_popcountll(w)+__builtin_popcountll(w>>64);}
int first(B w){return uint64_t(w)?__builtin_ctzll(w):64+__builtin_ctzll(w>>64);}
Q encode(E const &F,S p,int t){
 Q r={};
 int a[128]={};
 for(int i=1;i<128;i++)a[i]=a[i&(i-1)]^(i==64?64:1<<p[__builtin_ctz(i)]);
 for(auto [x,y]:F){
    int u=t^a[x],v=t^a[y];r[__builtin_ctz(u^v)]|=B(1)<<min(u,v);
 }
 return r;
}
S counts(E const&F){
 S s={};for(auto [x,y]:F)if((x^y)!=64)s[__builtin_ctz(x^y)]++;return s;
}
map<S,vector<Q>> db;
int greedy(const Q &x,const Q &y){
  B taken=0,mid;
  #define UNIT(k) mid=(x[k]&y[k]) & ~(taken | (taken>>(1<<k))); taken |=mid|(mid<<(1<<k))
  UNIT(0);UNIT(1);UNIT(2);UNIT(3);UNIT(4);UNIT(5);UNIT(6);
  if(pop(taken)>=88)return 0;
  taken=0;
  UNIT(5);UNIT(4);UNIT(3);UNIT(2);UNIT(1);UNIT(0);UNIT(6);
  if(pop(taken)>=88)return 1;
  array<int,128> mate,dir{};
  mate.fill(-1);
  for(int k=0;k<7;k++)for(B m=x[k]&y[k];m;m&=m-1){
      int a=first(m),u=1<<k;
      dir[a]|=u;dir[a^u]|=u;
  }
  B visits;
  auto dfs=[&](auto&self,int i)->bool{
    for(int m=dir[i];m;m&=m-1){
       int j=i^(m&-m);if((visits>>j)&1)continue;
       visits|=B(1)<<j;
       if(mate[j]<0||self(self,mate[j])){mate[j]=i;return true;}
    }
    return false;
  };
  int l=0;
  for(int j=0;j<128;j++)if(!__builtin_parity(j)){
     visits=0;l+=dfs(dfs,j);
  }
  if(l>=44)return 2;
  return 3;
}
int main(int argc,char **argv){
 int stride=argc>2?atoi(argv[2]):1;
 ifstream f(argv[1]);
 S base={0,1,2,3,4,5};
 for(int i=0;i<74;i++){
    E g(300);for(auto &[u,v]:g)f>>u>>v;
    S q=counts(g),p=base;
    do{
       S s;for(int j=0;j<6;j++)s[p[j]]=q[j];
       if(!is_sorted(s.begin(),s.end()))continue;
       for(int t=0;t<128;t++)db[s].push_back(encode(g,p,t));
    }while(next_permutation(p.begin(),p.end()));
 }
 for(auto &[s,v]:db){
    sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());cout<<"near "<<v.size()<<endl;
 }
 int id=-1;
 long count[5]={};
 for(uint32_t a[24];cin>>a[0];){
    for(int k=1;k<24;k++)cin>>a[k];
    if(++id%stride)continue;
    E g;
    for(int k=0;k<20;k++){
        int i=k%5,off=(k/5%2)*64+(k/10)*32;
        for(unsigned w=a[k];w;w&=w-1){int x=__builtin_ctz(w);x+=off+((x>>i)<<i);g.emplace_back(x,x+(1<<i));}
    }
    for(int k=20;k<23;k++)for(unsigned w=a[k];w;w&=w-1){
      int x=__builtin_ctz(w)+(k==22?64:0);
      g.emplace_back(x,x+(k==20?64:32));
    }
    assert(g.size()==287);
    S q=counts(g),p=base,move;
    for(auto &r:q)r=85-r;
    sort(p.begin(),p.end(),[&](int i,int j){return pair(q[i],i)<pair(q[j],j);});
    for(int i=0;i<6;i++)move[p[i]]=i;
    sort(q.begin(),q.end());
    assert(db.count(q));
    auto x=encode(g,move,0);
    for(auto &y:db[q])count[greedy(x,y)]++;
 }
 for(auto r:count)cout<<r<<" ";cout<<endl;
}
