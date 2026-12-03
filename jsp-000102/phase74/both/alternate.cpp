// Alternative exhaustive placement and matching scan. Shares the CUDA batch driver.
#include<bits/stdc++.h>
using namespace std;
using U=unsigned;using W=uint64_t;using G=array<U,6>;using S=array<int,6>;
static_assert(sizeof(U)==4);
int seat(int v){return (v>>1)+32*(popcount(U(v))%2);}
S counts(G g){S s;for(int i=0;i<6;i++)s[i]=popcount(g[i]);return s;}
G unpack(G g){
 G w{};
 for(int x=0;x<64;x++)if(popcount(U(x))%2==0)for(int d=0;d<6;d++){
   int low=(1<<d)-1,k=(x&low)|((x>>1)&~low);
   if((g[d]>>k)&1U)w[d]|=1U<<(x>>1);
 }
 return w;
}
struct Data{
 vector<G>b;map<S,pair<int,int>>groups;
 Data(const char*file){
  ifstream inp(file);map<S,vector<G>>tab;
  // Derive every coordinate permutation on even sites, then every translate.
  vector<array<int,32>>perm;vector<S>axes;
  S a{0,1,2,3,4,5};
  do{
    array<int,32>dest;
    for(int i=0;i<32;i++){
       int x=2*i+(popcount(U(i))&1),y=0;
       for(int d=0;d<6;d++)if(x>>d&1)y+=1<<a[d];
       dest[i]=y>>1;
    }
    perm.push_back(dest);axes.push_back(a);
  }while(next_permutation(a.begin(),a.end()));
  for(int seed=0;seed<122;seed++){
     G raw;int orbit;for(U &w:raw)inp>>w;inp>>orbit;assert(inp);
     raw=unpack(raw);vector<G>ims;ims.reserve(46080);
     for(int i=0;i<720;i++){
        G u[32]={};
        for(int j=0;j<32;j++)for(int d=0;d<6;d++)
           for(U v=raw[d];v;v&=v-1)u[j][axes[i][d]]|=1U<<(j^perm[i][countr_zero(v)]);
        for(int j=0;j<32;j++){
           G odd;for(int d=0;d<6;d++)odd[d]=u[j^((1<<d)>>1)][d];
           ims.push_back(odd);ims.push_back(u[j]);
        }
     }
     sort(ims.begin(),ims.end());ims.erase(unique(ims.begin(),ims.end()),ims.end());assert(ims.size()==orbit);
     for(G g:ims)tab[counts(g)].push_back(g);
  }
  b.reserve(3375360);
  for(auto&[s,gs]:tab){int n=b.size();b.insert(b.end(),gs.begin(),gs.end());groups[s]={n,b.size()};}
  assert(b.size()==3375360);
 }
};
struct Task{G q;int lo,hi,id,cap;};
struct Result{int count;W free;};
Result compute(G x,G y,W ok=~W(0)){
  U l=ok,r=ok>>32,adj[32]={};int mate[32];
  for(int d=0;d<6;d++)for(U v=x[d]&y[d]&l;v;v&=v-1){
     int a=countr_zero(v);adj[a]|=1U<<(a^((1<<d)>>1));
  }
  U rem=0;
  // Each right-side mate index is read only after occupying its site.
  auto augment=[&](auto&self,int u)->bool{
     while(U v=rem&adj[u]){
        U z=v&r;if(!z)z=v;int a=countr_zero(z);z=1U<<a;rem&=~z;
        if((r&z)||self(self,mate[a])){r&=~z;mate[a]=u;return true;}
     }
     return false;
  };
  
    int n=0;
    for(U v=l;v;v&=v-1){
      int i=countr_zero(v);U choices=r&adj[i];
      if(choices){
         int k=countr_zero(choices);
         mate[k]=i; ++n;
         l-=1u<<i; r-=1u<<k;
      }
    }
    for(U v=l;v;v&=v-1){rem=ok>>32;int a=countr_zero(v);
    if(augment(augment,a)){n++;l^=1U<<a;}}
  return {n,l|(W(r)<<32)};
}
#ifdef GPU
#include "gpu.hpp"
#else
struct Filter{
 const Data&b;Filter(const Data&v,const char*):b(v){}
 template<class F>void pass(vector<Task>&t,F fn){
   for(int i=0;i<int(t.size());i++)if(t[i].cap>=0){
      auto q=t[i];
      for(int j=q.lo;j<q.hi;j++){
         U a=~U(0),c=a;
         for(int d=0;d<6;d++){
            int s=(1<<d)>>1;U m=(~0U)/((1U<<s)+1);
            auto toggle=[&](U v)->U{return s?((v>>s)&m)|((v&m)<<s):v;};
            U e=b.b[j][d]&q.q[d]&a&toggle(c);a^=e;c^=toggle(e);
         }
         if(32-popcount(a)<=q.cap)fn(i,j);
      }
   }
 }
};
#endif
int main(int argc,char**argv){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  int n=atoi(argv[2]);assert(n>0);
  Data db(argv[1]);Filter device(db,argv[3]);
  using Keys=vector<array<int,4>>;
  map<S,Keys>keys;
  // Cartesian product of quota pairs, indexed by the complementary near quota.
  for(auto &[s,a]:db.groups)for(auto &[t,b]:db.groups){
     S u;for(int d=0;d<6;d++)u[d]=85-s[d]-t[d];
     keys[u].push_back({a.first,a.second,b.first,b.second});
  }
  auto tm=chrono::steady_clock::now();auto c=clock();long id=0;
  for(;;){
    vector<Task>t;vector<W>H;W h;
    while(H.size()<size_t(n)&&cin>>h){
      W sel=0;for(int i=0;i<64;i++)if(!(h>>i&1))sel|=W(1)<<seat(i);
      G near[2];
      for(auto &u:near){for(U &w:u)cin>>w;u=unpack(u);}
      S q;for(int d=0;d<6;d++){cin>>q[d];assert(q[d]>=popcount(near[0][d])+popcount(near[1][d]));}
      assert(cin&&(popcount(sel)==51||popcount(sel)==52)&&accumulate(q.begin(),q.end(),0)==246);
      int k=H.size();H.push_back(sel);
      for(auto r:keys[q]){
        int bound=22-2*(r[1]-r[0]>=r[3]-r[2]);
        t.push_back({near[0],r[0],r[1],k,bound});
        t.push_back({near[1],r[2],r[3],k,42-bound});
      }
    }
    if(H.empty())break;
    struct Opt{int id,n;W left;};
    vector<vector<Opt>>v(t.size());vector<int>extra(t.size(),-1);
    device.pass(t,[&](int i,int j){
      auto [m,u]=compute(db.b[j],t[i].q);
      if(m<=t[i].cap){v[i].push_back({j,m,u});extra[i^1]=max(extra[i^1],43-m);}
    });
    for(int i=0;i<int(t.size());i++)swap(extra[i],t[i].cap);
    device.pass(t,[&](int i,int j){
      auto [m,u]=compute(db.b[j],t[i].q);
      if(extra[i]<m&&m<=t[i].cap)v[i].push_back({j,m,u});
    });
    vector<array<long,3>>count(H.size());
    for(int i=0;i<int(t.size());i+=2){
      int k=t[i].id;auto &r=count[k];
      
      int side=i;
      if(v[i+1].size()>v[i].size()){swap(v[i],v[i+1]);side++;}
      std::sort(v[i+1].begin(),v[i+1].end(),[](Opt x,Opt y){return x.n<y.n;});
      for(auto a:v[i])for(auto b:v[i+1]){
        if(a.n+b.n>43)break;
        r[0]++;auto f=db.b[a.id],g=db.b[b.id];
        if(compute(f,g).count>popcount(H[k])-24)continue;r[1]++;
        W triples=a.left&b.left&H[k];
        if(a.n+b.n+popcount(triples)+compute(f,g,~triples).count<=19+popcount(H[k])){
          // Preserve graph and cardinality, change the exposed vertices by
          // translating the two endpoint arrays before re-matching.
          auto open=[](G x,G y,int q){
             G d={};
             for(int k=0;k<6;k++)for(U v=x[k]&y[k];v;v&=v-1)d[k]|=1u<<(q^countr_zero(v));
             W u=compute(d,d).free,z=0;
             for(;u;u&=u-1)z|=1ull<<(q^countr_zero(u));
             return z;
          };
          W U0[32],U1[32];bool found=false;
          for(int q=0;q<32;q++){
             U0[q]=open(f,t[side].q,q);
             U1[q]=open(g,t[side^1].q,q);
          }
          for(int p=0;p<32&&!found;p++)for(int q=0;q<32&&!found;q++){
             W w=U0[p]&U1[q]&H[k];
             found=a.n+b.n+popcount(w)+compute(f,g,~w).count>19+popcount(H[k]);
          }
          if(!found)r[2]++;
        }
      }
    }
    for(auto r:count)cout<<id++<<" "<<r[0]<<" "<<r[1]<<" "<<r[2]<<"\n";
    cout.flush();
  }
  cerr<<id<<" "<<(clock()-c)/double(CLOCKS_PER_SEC)<<" "<<chrono::duration<double>(chrono::steady_clock::now()-tm).count()<<endl;
}
