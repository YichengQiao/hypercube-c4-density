#include<bits/stdc++.h>
using namespace std;
using G=array<uint16_t,5>;
using W=array<uint32_t,6>;
using S=array<int,5>;
int add(int x,int d){int t=(1<<d)-1;return (x&t)+2*(x&~t);}
int del(int x,int d){int t=(1<<d)-1;return (x&t)+((x>>1)&~t);}
G face(W w,int d,int b){
 G g={};
 for(int i=0;i<5;i++){
  int j=i+(i>=d),k=d-(j<d);
  for(int y=0;y<16;y++)g[i]|=((w[j]>>(add(y,k)+(b<<k)))&1)<<y;
 }
 return g;
}
int N(int x){return __builtin_popcount(x);}
S spec(G g){S s;for(int i=0;i<5;i++)s[i]=N(g[i]);return s;}
int n(G g){S s=spec(g);return accumulate(s.begin(),s.end(),0);}
struct Chart {
 S p;uint8_t v[32];uint16_t pos[5][16];
 Chart(S q,int t):p(q){
  for(int x=0;x<32;x++){
   int y=t;for(int i=0;i<5;i++)y^=((x>>i)&1)<<p[i];v[x]=y;
  }
  for(int i=0;i<5;i++)for(int x=0;x<16;x++)pos[i][x]=1<<del(v[add(x,i)],p[i]);
 }
 G operator()(G g)const{
  G r={};
  for(int i=0;i<5;i++)for(unsigned m=g[i];m;m&=m-1)r[p[i]]|=pos[i][__builtin_ctz(m)];
  return r;
 }
 uint32_t operator()(uint32_t w)const{
  uint32_t r=0;for(;w;w&=w-1)r|=1u<<v[__builtin_ctz(w)];return r;
 }
 Chart inverse()const{
  S q;for(int i=0;i<5;i++)q[p[i]]=i;
  return Chart(q,find(v,v+32,0)-v);
 }
};
using Block=tuple<int,G,uint32_t>;
struct H{size_t operator()(G const&g)const{size_t v=0;for(int t:g)v=v*123456789+t;return v;}};
vector<Chart> maps;
unordered_map<G,vector<Block>,H> lookup;
map<G,set<Block>> memo;
const set<Block>& extend(G g){
 if(memo.count(g))return memo[g];
 auto &s=memo[g];
 for(auto &p:maps){
  auto it=lookup.find(p(g));if(it==lookup.end())continue;
  auto m=p.inverse();
  for(auto &[t,z,u]:it->second)s.emplace(t,m(z),m(u));
 }
 return s;
}
using Anchor=tuple<int,int,int,G,G,uint32_t>;
vector<Anchor> roots;
void init(){
 S p={0,1,2,3,4};
 do{for(int t=0;t<32;t++)maps.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()));
 for(int t,id;cin>>t>>id;){
  W w;for(auto &a:w)cin>>a;
  for(int j=0;j<6;j++){
   G x=face(w,j,0),y=face(w,j,1); assert(n(x)+n(y)+N(w[j])==t);
   if(N(w[j])==25)roots.emplace_back(t,id,j,x,y,w[j]);
   lookup[x].emplace_back(t,y,w[j]);
   lookup[y].emplace_back(t,x,w[j]);
  }
 }
 assert(roots.size()==486);
}
S operator+(S a,S b){for(int i=0;i<5;i++)a[i]+=b[i];return a;}
struct Join {G x,y,d,e; uint32_t w,u,v; int t,k;};
using Pair=pair<G,G>;
vector<Join> choices;
int matching(G d,G e,uint32_t B){
  uint32_t to[32]={};
  for(int i=0;i<5;i++)for(unsigned m=d[i]&e[i];m;m&=m-1){
     int x=add(__builtin_ctz(m),i),y=x+(1<<i);
     if(((B>>x)&(B>>y)&1)==0)continue;
     if(N(x)&1)swap(x,y);
     to[x]|=1u<<y;
  }
  int mate[32];fill(mate,mate+32,-1);
  int out=0;
  uint32_t visited=0;
  auto search=[&](auto &&search,int x)->bool{
     while(to[x]&~visited){
       int y=__builtin_ctz(to[x]&~visited);
       visited|=1u<<y;
       if(mate[y]<0||search(search,mate[y])){mate[y]=x;return true;}
     }
     return false;
  };
  for(int x=0;x<32;x++){visited=0;if(search(search,x))out++;}
  return out;
}
void pairup(){
 map<Pair,vector<int>> table;
 for(int i=0;i<choices.size();i++)table[{choices[i].d,choices[i].e}].push_back(i);
 map<tuple<int,int,int>,array<long,5>> counts;
 map<S,int> profiles;
 for(int i=0;i<choices.size();i++){
  auto &[x,y,d,e,w,u,v,t,k]=choices[i];
  if(t<132)continue;
  auto z=spec(x)+spec(y)+spec(d)+spec(e);
  for(auto &p:maps){
   Pair key={p(d),p(e)};
   for(int flip=0;flip<2;flip++,swap(key.first,key.second)){
    auto it=table.find(key);if(it==table.end())continue;
    for(int ii:it->second){
     auto &[a,b,c,f,W,U,V,T,K]=choices[ii];
     auto &l=counts[{k,K,T}];l[0]++;
     S s=spec(a)+spec(b);
     S q;
     for(int r=0;r<5;r++)q[r]=85-z[r]-s[p.p[r]];
     S sq=q;sort(sq.begin(),sq.end());if(accumulate(q.begin(),q.end(),0)>101||sq[4]>21)continue;
     l[1]++;profiles[sq]++;
     if(accumulate(q.begin(),q.end(),0)-sq[0]>82)continue;
     l[2]++;
     uint32_t B=~(p(w&u&v)|(W&U&V));
     if(N(B)>=11){
       l[3]++;
       if(N(B)-matching(c,f,B)>=11){
         assert(K==263 && T==131 && t==132 && n(d)+n(e)==111 && accumulate(q.begin(),q.end(),0)==101);
         l[4]++;
         auto a=q+spec(x)+spec(y);sort(a.begin(),a.end());
         cout<<"remain ";for(int i:a)cout<<" "<<i;cout<<"\n";
       }
     }
     if(k==264&&K==264){
        auto h=p.inverse();
        G m=h(flip?b:a),r=h(flip?a:b);
        auto mu=h(flip?V:U), mv=h(flip?U:V),mw=h(W);
        cout<<"rec";
        for(int i:q)cout<<" "<<i;
        for(auto g:{x,y,m,r,d,e})for(uint16_t k:g)cout<<" "<<k;
        for(auto w:{w,u,v,mw,mu,mv})cout<<" "<<w;
        cout<<"\n";
     }
    }
   }
  }
 }
 for(auto [k,m]:counts){auto [s,t,u]=k;cout<<"join "<<s<<" "<<t<<" "<<u;for(auto z:m)cout<<" "<<z;cout<<"\n";}
 for(auto [q,n]:profiles){for(int z:q)cout<<z<<" ";cout<<"count "<<n<<"\n";}
}
int main(int argc,char**argv){
 init();
 map<tuple<int,int,int>,long> totals;
 for(auto &[t,id,j,x,y,w]:roots){
  int lo=t==132?110:111;
  for(auto &[n1,d,u]:extend(x))if(n(d)>=lo-56) for(auto &[n2,e,v]:extend(y)) if(n1+n2>=263&&n(d)+n(e)>=lo){
    assert(n(d)+n(e)<=111);
    totals[{t,n1+n2,n(d)+n(e)}]++;
    if(argc>1||n1+n2==264)choices.push_back(Join{x,y,d,e,w,u,v,t,n1+n2});
  }
 }
 for(auto [k,m]:totals){auto [s,t,u]=k;cout<<s<<" "<<t<<" "<<u<<" "<<m<<"\n";}
 pairup();
}
