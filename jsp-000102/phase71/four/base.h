#include<bits/stdc++.h>
using namespace std;
using G=array<uint16_t,5>;
using V=array<int,5>;
V spec(G g){V a;for(int i=0;i<5;i++)a[i]=popcount(g[i]);return a;}
int sum(V a){return accumulate(a.begin(),a.end(),0);}
struct R {array<G,2> g;unsigned holes;};
struct hashg{size_t operator()(G const& x)const{size_t r=0;for(auto c:x)r=r*1000003+c;return r;}};
int del(int x,int i){return (x&((1<<i)-1))|((x>>(i+1))<<i);}
int ins(int x,int i){return (x&((1<<i)-1))|((x>>i)<<(i+1));}
struct iso {
 V p;int tr;
 array<array<uint16_t,512>,5> table;
 iso(V P,int t):p(P),tr(t){
  for(int d=0;d<5;d++)for(int h=0;h<2;h++){
   auto l=table[d].data()+256*h;l[0]=0;
   for(int k=0;k<8;k++){
     int x=ins(8*h+k,d),y=tr;for(int i=0;i<5;i++)y^=((x>>i)&1)<<p[i];
     for(int j=0;j<1<<k;j++)l[j+(1<<k)]=l[j]|1<<del(y,p[d]);
   }
  }
 }
 G move(G g)const{
   G y;for(int d=0;d<5;d++)y[p[d]]=table[d][g[d]&255]|table[d][256+(g[d]>>8)];
   return y;
 }
};
using M=uint32_t;
int size5(G g){return sum(spec(g));}
M translate(const iso&m,M w){
 M z=0;while(w){int x=countr_zero(w);w&=w-1;int y=m.tr;for(int d=0;d<5;d++)y^=((x>>d)&1)<<m.p[d];z|=1u<<y;}return z;
}
struct Edges {
 M adj[32]{},black=0;
 Edges(G a,G b){
   for(int i=0;i<5;i++)for(M z=a[i]&b[i];z;z&=z-1){
     int x=ins(countr_zero(z),i),y=x|(1<<i);adj[x]|=1u<<y;adj[y]|=1u<<x;black|=1u<<(popcount(M(x))%2?x:y);
   }
 }
 bool enough(M avail,int size){
   int budget=popcount(avail)-size;if(budget<0)return false;
   int mate[32];fill_n(mate,32,-1);
   M v;auto aug=[&](auto&self,int x)->bool{
      while(adj[x]&v){
         int t=countr_zero(adj[x]&v);v^=1u<<t;
         if(mate[t]<0||self(self,mate[t])){mate[t]=x;return true;}
      }return false;
   };
   for(M w=black&avail;w;w&=w-1){
      v=avail;if(aug(aug,countr_zero(w))&& --budget<0)return false;
   }
   return true;
 }
};
vector<iso> K;vector<R> P,Q;
void read(int k){
 V p={0,1,2,3,4};K.reserve(3840);
 do{for(int t=0;t<32;t++)K.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()));
 int n;
 while(cin>>n){
  unsigned s[6];for(auto&x:s)cin>>x;
  for(int h=0;h<6;h++){
    R r={};r.holes=~s[h];
    for(int d=0;d<6;d++)if(d!=h){
      int b=h-(d<h);for(int x=0;x<32;x++)if(s[d]>>x&1)r.g[(x>>b)&1][d-(h<d)]|=1u<<del(x,b);
    }
    if(popcount(r.holes)==13-k)Q.push_back(r);
    if(n==132){P.push_back(r);swap(r.g[0],r.g[1]);P.push_back(r);}
  }
 }
}

