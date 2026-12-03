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
int main(){
 V p={0,1,2,3,4};
 for(int b=0;b<5;b++)for(int v=0;v<32;v++)if(!(v>>b&1))mask[b]|=1u<<v;
 do{
  Perm f={p,{}};
  for(int x=1;x<32;x++)f.a[x]=f.a[x&(x-1)]+(1<<p[countr_zero((unsigned)x)]);
  group.push_back(f);
 }while(next_permutation(p.begin(),p.end()));
 vector<Room> centers;set<K> sides;map<L,set<L>> nbr;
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
    if(n==131&&cs[h]!=24)continue;
    Room r={};int seq[2]={0,0};
    for(int x=0;x<64;x++){
      int z=(x>>h)&1,t=seq[z]++;
      for(int j=0,d=0;j<6;j++){
        if(j==h){if(!(incidence[x]>>h&1))r.m|=1u<<t;continue;}
        if(incidence[x]>>j&1)r.k[z][d]|=1u<<t;
        d++;
      }
    }
    if(cs[h]==24){
      centers.push_back(r);for(auto &a:r.k)nbr[a];
    }
    if(n==132)for(int z=0;z<2;z++)if(size5(r.k[z])>=54)sides.insert({r.k[z],r.k[1-z]});
  }
 }
 map<V,set<V>> arm106;
 for(K k:sides)transform(k,[&](const Perm& p,int tr,const K&g){
  auto it=nbr.find(g[1]);if(it!=nbr.end())it->second.insert(g[0]);
  if(tr==0&&size5(g[0])==56)arm106[counts(g[0])].insert(counts(g[1]));
 });
 map<K,vector<Room>> pairs;long tries=0;
 for(Room c:centers)for(const L&x:nbr[c.k[0]])for(const L&y:nbr[c.k[1]]){
   int s=size5(x)+size5(y);
   if(s+size5(c.k[0])+size5(c.k[1])<218)continue;
   pairs[{x,y}].push_back(c);
   if(s!=112)continue;
   const V a=counts(x),b=counts(y),j=counts(c.k[0]),k=counts(c.k[1]);
   for(auto u:arm106[a])for(auto v:arm106[b]){
    if(accumulate(u.begin(),u.end(),accumulate(v.begin(),v.end(),0))!=106)continue;
    tries++;bool ok=true;
    for(int d=0;d<5;d++){
      int bq=u[d]+v[d],cq=j[d]+k[d],r=85-bq-cq-a[d]-b[d];
      if(bq>24||r>20||bq+r<38||cq+r<38)ok=false;
    }
    if(ok)throw runtime_error("Possible 106!");
   }
 }
 cerr<<"106 tests "<<tries<<endl;
 set<vector<unsigned>> out;
 for(auto&[key,rs]:pairs)transform(key,[&](const Perm&p,int t,K x){
  for(int sw=0;sw<2;sw++){
    if(sw)swap(x[0],x[1]);
    auto it=pairs.find(x);if(it==pairs.end())continue;
    for(auto&a:rs){
     Room q=p(a,t,sw);
     for(auto&r:it->second){
      bool ok=true;
      for(int d=0;d<5;d++){
        auto size=[&](const K&a){return (popcount(a[0][d])+popcount(a[1][d]))/2;};
        int c=size(q.k),b=size(r.k),z=85-c-b-size(x);
        if(z>20||z+c<38||z+b<38)ok=false;
      }
      if(ok){
        vector<unsigned>v={r.m,q.m};
        append(v,x);append(v,r.k);append(v,q.k);
        out.insert(v);
      }
     }
    }
  }
 });
 for(auto&v:out){for(unsigned x:v)cout<<x<<' ';cout<<'\n';}
}
