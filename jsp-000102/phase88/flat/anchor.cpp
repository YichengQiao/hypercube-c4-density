#include <fstream>
#include <unordered_map>
using V=uint64_t;
V unit(int k){return V(1)<<(8*k);}
constexpr V ones=0x0001010101010101;
using Axis=array<int,7>;
using Perm=array<uint16_t,1024>;
using Ar=array<uint16_t,8>;
vector<int> E;
Perm move(Axis p,int shift){
 Perm t{};int y[128]={shift};
 for(int i=1;i<128;i++)y[i]=y[i&(i-1)]^(1<<p[countr_zero(unsigned(i))]);
 for(int e:E)t[e]=edge(y[e/8],p[e%8]);
 return t;
}
struct Part {
 Ar v;V sums;int forced;
};
int incid[16384]={};
Part readPart(Ar v,int n){
 Part r{v};
 for(int i=0;i<n;i++)for(int d=0;d<6;d++)incid[squares[v[i]][d]]|=1<<i;
 for(int i=0;i<n;i++){
  r.sums+=unit(v[i]%8);bool lost=false;
  for(int d=0;d<6;d++){
   int f=squares[v[i]][d],h=incid[f];
   if(pc(h)%2==0)lost=true;
   else if(countr_zero(unsigned(h))==i)r.sums+=unit(f/2048)+unit(f/256%8);
  }
  if(!lost)r.forced|=1<<i;
 }
 for(int i=0;i<n;i++)for(int d=0;d<6;d++)incid[squares[v[i]][d]]=0;
 return r;
}
Perm root[1024],normal[1024];
int folded[1024]={};
int key(int a,int b,int c){return (a<<20)|(min(b,c)<<10)|max(b,c);}
int main(int ac,char**av){
 geometry();weight=atoi(av[2]);int n=atoi(av[3]),m=15-n;
 for(int e:all_edges)if(endv(e)<128)E.push_back(e);
 // Pick a single rigid motion rooting each edge, then allow every
 // rotation and both translations fixing that root (unordered).
 Axis p{0,1,2,3,4,5,6};
 for(int e:E){
   auto q=p;swap(q[0],q[e%8]);
   auto r=move(q,0);
   for(int f:E)root[e][f]=r[edge((f/8)^(e/8),f%8)];
   assert(!root[e][e]);folded[e]=1024;
 }
 vector<Perm> acts;
 do{for(int i:{0,1})acts.push_back(move(p,i));}
 while(next_permutation(p.begin()+1,p.end()));
 for(int e:E)for(auto&t:acts)if(folded[e]>t[e]){folded[e]=t[e];normal[e]=t;}
 vector<Part>left;
 unordered_map<int,vector<int>>lookup;
 Ar v{}; ifstream file(av[4]);assert(file);
 while(file>>v[0]){
   for(int i=1;i<n;i++)file>>v[i];
   vector<Ar>cand;
   for(int i=0;i<n;i++)for(auto&t:acts){
     Ar b{};for(int j=0;j<n;j++)b[j]=t[root[v[i]][v[j]]];
     sort(b.begin(),b.begin()+n);assert(!b[0]);cand.push_back(b);
   }
   sort(cand.begin(),cand.end());cand.erase(unique(cand.begin(),cand.end()),cand.end());
   for(auto b:cand){
     Part part=readPart(b,n);int id=left.size();bool mine=false;
     for(int i=1;i<n;i++)if(folded[b[i]]==b[i])
      for(int j=1;j<n;j++)if(j!=i)
       for(int k=1;k<j;k++)if(k!=i){
         int mask=1|(1<<i)|(1<<j)|(1<<k);
         if(part.forced&~mask)continue;
         lookup[key(b[i],b[j],b[k])].push_back(id);mine=true;
       }
     if(mine)left.push_back(part);
   }
 }
 long queried=0;
 int w[15],present[1024]={};
 while(cin>>v[0]){
  for(int i=1;i<m;i++)cin>>v[i];
  Part b=readPart(v,m);
  for(int i=0;i<m-3;i++)for(int j=i+1;j<m-2;j++){
   if(b.forced&((1<<j)-1-(1<<i)))continue;
   auto &r=root[v[i]],&t=normal[r[v[j]]];
   Ar u{};for(int k=0;k<m;k++){u[k]=t[r[v[k]]];present[u[k]]=1;w[k]=u[k]+(m==8?1024:0);}
   V raw=0;for(int d=0;d<7;d++)
     raw+=((b.sums>>(8*d))&255)*unit(t[r[d]]%8);
   for(int k=j+1;k<m;k++)for(int l=k+1;l<m;l++){
     int mask=(1<<i)|(1<<j)|(1<<k)|(1<<l);
     if(b.forced&~mask)continue;
     auto it=lookup.find(key(u[j],u[k],u[l]));
     if(it==lookup.end())continue;
     V z=raw+121*ones-2*(1+unit(u[j]%8)+unit(u[k]%8)+unit(u[l]%8));
     for(int id:it->second){
       queried++;
       auto &a=left[id];if(((z+a.sums)&(128*ones))!=128*ones)continue;
       int overlap=0;for(int pos=0;pos<n;pos++){
         int e=a.v[pos];overlap+=present[e];w[m+pos]=e+(n==8?1024:0);
       }
       if(overlap==4)inspect(w);
     }
   }
   for(int k=0;k<m;k++)present[u[k]]=0;
  }
 }
 cerr<<left.size()<<" "<<queried<<" "<<N<<" "<<G<<" "<<signatures.size()<<endl;
}
