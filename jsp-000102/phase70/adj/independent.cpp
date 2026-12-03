// Independent atlas development. Each word marks all vertices incident in one direction.
#include<bits/stdc++.h>
using namespace std;
using V=array<int,5>;
using L=array<unsigned,5>;
using K=array<L,2>;
struct Room { K k; unsigned m; };
int size5(const L&a){int s=0;for(unsigned x:a)s+=popcount(x)/2;return s;}
V counts(const L&a){V c; for(int i=0;i<5;i++)c[i]=popcount(a[i])/2;return c;}
unsigned mask[5];
unsigned shift(unsigned x,int i){return ((x&mask[i])<<(1<<i))|((x&~mask[i])>>(1<<i));}
struct Perm{
 V p;array<unsigned,32>a;
 unsigned place(unsigned v)const{
  unsigned z=0;while(v){z|=1u<<a[countr_zero(v)];v&=v-1;}return z;
 }
 L go(L x)const{L y;for(int j=0;j<5;j++)y[p[j]]=place(x[j]);return y;}
 Room operator()(Room r,int t,int sw)const{
   Room s={{go(r.k[sw]),go(r.k[1-sw])},place(r.m)};
   for(int b=0;b<5;b++)if(t>>b&1){
     s.m=shift(s.m,b);for(auto&w:s.k)for(auto&v:w)v=shift(v,b);
   }
   return s;
 }
};
vector<Perm> group;
template<class Fn>void transform(K k,Fn f){
 for(auto &p:group){K x={p.go(k[0]),p.go(k[1])};
  for(int g=0;g<32;g++){
   if(g){int b=countr_zero((unsigned)g);for(auto&w:x)for(auto&y:w)y=shift(y,b);}
   f(p,g^(g>>1),x);
  }
 }
}
void append(vector<unsigned>&v,K const&k){
 for(auto&w:k)for(int d=0;d<5;d++){
   unsigned a=0,b=0;
   for(int u=0;u<32;u++)if(!(u>>d&1))a|=((w[d]>>u)&1)<<b++;
   v.push_back(a);
 }
}
bool available(const L&a,const L&b,unsigned sites,int target){
 unsigned adj[32]={};
 for(int d=0;d<5;d++)for(unsigned v=sites&a[d]&b[d];v;v&=v-1){
  int i=countr_zero(v);adj[i]|=1u<<(i^(1<<d));}
 auto search=[&](auto &self,unsigned s)->bool{
   if(popcount(s)<target)return false;
   int best=0,t=-1;
   for(unsigned v=s;v;v&=v-1){int x=countr_zero(v),n=popcount(adj[x]&s);if(n>best)best=n,t=x;}
   return !best||self(self,s&~adj[t])||self(self,s^(1u<<t));
 };
 return search(search,sites);
}
int main(){
 V p={0,1,2,3,4};
 for(int b=0;b<5;b++)for(int v=0;v<32;v++)if(!(v>>b&1))mask[b]|=1u<<v;
 do{
  Perm f={p,{}};
  for(int x=1;x<32;x++)f.a[x]=f.a[x&(x-1)]+(1<<p[countr_zero((unsigned)x)]);
  group.push_back(f);
 }while(next_permutation(p.begin(),p.end()));
 vector<Room> centers;vector<Room>sides;map<L,set<pair<L,unsigned>>>nbr;
 int n;
 while(cin>>n){
  unsigned incidence[64]={};array<int,6> cs={};
  for(int d=0;d<6;d++){
    unsigned w;cin>>w;int b=0;
    for(int x=0;x<64;x++)if(!(x>>d&1))if(w>>b++&1){
      incidence[x]|=1<<d;incidence[x+(1<<d)]|=1<<d;cs[d]++;
    }
  }
  for(int h=0;h<6;h++){
    if(n==131&&cs[h]!=25)continue;
    Room r={};int seq[2]={0,0};
    for(int x=0;x<64;x++){
      int z=(x>>h)&1,t=seq[z]++;
      for(int j=0,d=0;j<6;j++){
        if(j==h){if(!(incidence[x]>>h&1))r.m|=1u<<t;continue;}
        if(incidence[x]>>j&1)r.k[z][d]|=1u<<t;
        d++;
      }
    }
    if(cs[h]==25){
      centers.push_back(r);for(auto &a:r.k)nbr[a];
    }
    if(n==132)for(int z=0;z<2;z++)if(size5(r.k[z])>=54)sides.push_back(Room{{r.k[z],r.k[1-z]},~r.m});
  }
 }

 int low=0;for(auto a:sides)if(size5(a.k[0])==56&&size5(a.k[1])==52)
 for(auto b:sides)if(size5(b.k[0])==56&&size5(b.k[1])==53)
 transform(b.k,[&](const Perm&p,int t,K x){
  low++;
  if(available(a.k[1],x[1],~0u,25))throw runtime_error("unexpected 105");
 });
 for(auto r:sides)transform(r.k,[&](const Perm&p,int t,K x){
   auto it=nbr.find(x[1]);if(it==nbr.end())return;
   unsigned joins=p.place(r.m);
   for(int d=0;d<5;d++)if(t>>d&1)joins=shift(joins,d);
   it->second.insert({x[0],joins});
 });
 int high=0;
 for(auto&r:centers)for(auto[x,u]:nbr[r.k[0]])for(auto[y,v]:nbr[r.k[1]]){
   if(size5(x)+size5(y)+size5(r.k[0])+size5(r.k[1])<217)continue;
   high++;
   if(!available(x,y,~(u&v)|r.m,11))continue;
   vector<unsigned> out;append(out,{x,y});append(out,r.k);
   for(unsigned k:out)cout<<k<<" ";cout<<r.m<<" "<<(u&v)<<" "<<u<<" "<<v<<endl;
 }
 cerr<<low<<" "<<high<<endl;
}

