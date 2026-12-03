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
bool quotas(G a,G b,G c,G d,int k){
 for(int i=0;i<5;i++){
   int y=popcount(c[i])+popcount(d[i]),x=85-popcount(a[i])-popcount(b[i])-y;
   if(x<38||x>44||y>29-k)return false;
 }return true;
}
bool joint(Edges&A,Edges&C,M block,int k){
 // select exactly 13-k missing positions on C, with remaining positions independent
 auto go=[&](auto &self,M left,M chosen,int r)->bool{
   if(r<0 ||!A.enough(~block|chosen,17-k-r))return false;
   int m=-1,mx=0;
   for(M b=left;b;b&=b-1){int t=countr_zero(b);int deg=popcount(C.adj[t]&left);if(deg>mx)mx=deg,m=t;}
   if(!mx)return A.enough(~block|chosen|left,17-k); // relaxation on free holes
   M bit=1u<<m,v=C.adj[m]&left;
   return self(self,left^bit,chosen|bit,r-1)||self(self,left^bit^v,chosen|v,r-mx);
 };
 return go(go,~0u,0,13-k);
}
void emit(G a,G b,G c,G d,M h,M block,M u,M v){
 for(G g:{a,b,c,d})for(auto x:g)cout<<x<<" ";
 cout<<h<<" "<<block<<" "<<u<<" "<<v<<"\n";
}
void high(int k){
 unordered_map<G,set<pair<G,M>>,hashg>ext;for(auto&r:Q)for(auto g:r.g)ext[g];
 for(auto&m:K)for(auto r:P){
   auto it=ext.find(m.move(r.g[1]));if(it!=ext.end())it->second.insert({m.move(r.g[0]),translate(m,r.holes)});
 }
 long c[4]={};for(R r:Q)for(auto [a,u]:ext[r.g[0]])for(auto[b,v]:ext[r.g[1]]){
   if(size5(a)+size5(b)+size5(r.g[0])+size5(r.g[1])<217+(k==4))continue;
   c[0]++;if(!quotas(a,b,r.g[0],r.g[1],k))continue;
   c[1]++;if(!Edges(a,b).enough(u|v|r.holes,17-k))continue;
   c[2]++;emit(a,b,r.g[0],r.g[1],r.holes,~(u|v),~u,~v);
 }
 cerr<<"high";for(long t:c)cerr<<" "<<t;cerr<<endl;
}
void low(int k){
 long c[4]={};
 for(int i=0;i<P.size();i++)for(int j=i;j<P.size();j++){
    auto r=P[i],s=P[j];int a=size5(r.g[0])+size5(s.g[0]),b=size5(r.g[1])+size5(s.g[1]);
    if(a+b<217+(k==4)||b+19+k>=131)continue;
    for(auto&m:K){
       c[0]++;G x=m.move(s.g[1]),y=m.move(s.g[0]);
       if(!quotas(r.g[0],y,r.g[1],x,k))continue;
       c[1]++;Edges C(r.g[1],x);
       if(!C.enough(~0u,19+k))continue;
       c[2]++;Edges A(r.g[0],y);M block=~(r.holes|translate(m,s.holes));
       if(!joint(A,C,block,k))continue;
       c[3]++;emit(r.g[0],y,r.g[1],x,0,block,~r.holes,~translate(m,s.holes));
    }
 }
 cerr<<"low";for(long t:c)cerr<<" "<<t;cerr<<endl;
}
int main(int argc,char**argv){
 int k=atoi(argv[1]);read(k);
 if(argc==2)high(k);else low(k);
}

