#include "full.cpp"
using H=array<array<uint64_t,7>,1>;using W=uint64_t;
using Sheet=array<W,7>;
void edge(Sheet&g,int x,int d){if(popcount((M)x)%2)x^=1<<d;g[d]|=1ull<<(x/2);}
template<int d> W reverseBit(W x){
  if constexpr(d==0)return x;
  else{
   constexpr int s=1<<(d-1);
   constexpr W lo=~W{0}/((1ull<<s)+1);
   return ((x&lo)<<s)|((x&~lo)>>s);
  }
}
template<int d> void greedy(W&x,W&y,const Sheet&m){
   W ok=m[d]&~x&~reverseBit<d>(y);
   x|=ok;y|=reverseBit<d>(ok);
}
bool reject(Sheet a,Sheet b){
  Sheet both;for(int d=0;d<7;d++)both[d]=a[d]&b[d];
  W x=0,y=0;
  #define G(d) greedy<d>(x,y,both)
  G(0);G(1);G(2);G(3);G(4);G(5);G(6);if(popcount(x)>=44)return true;
  x=0;y=0;G(5);G(4);G(3);G(2);G(1);G(0);G(6);if(popcount(x)>=44)return true;
  #undef G
  W adj[64]={};
  for(int d=0;d<7;d++)for(W m=a[d]&b[d];m;m&=m-1){
    int u=countr_zero(m),v=u^((1<<d)>>1);adj[u]|=1ull<<v;}
  int mate[64];fill_n(mate,64,-1);W seen;int n=0;
  auto rec=[&](auto&self,int x)->bool{
    while(adj[x]&~seen){
      int t=countr_zero(adj[x]&~seen);seen|=1ull<<t;
      if(mate[t]<0||self(self,mate[t])){mate[t]=x;return true;}
    }return false;
  };
  for(int i=0;i<64;i++){seen=0;if(rec(rec,i)&&++n>=44)return true;}
  return false;
}
int main(){
 vector<pair<V,Sheet>> known;
 int n,m;cin>>n>>m;
 for(int i=0;i<n;i++){
    Sheet card={};V q={};for(int j=0;j<298;j++){
      int x,y;cin>>x>>y;int d=countr_zero((M)(x^y));edge(card,x,d);if(d<5)q[d]++;}
    known.push_back({q,card});
 }
 long long pairs=0;int exacts=0;
 for(int z=0;z<m;z++){
    array<G,4>g;for(auto&v:g)for(auto&x:v)cin>>x;
    M holes,block,a,b;cin>>holes>>block>>a>>b;Edges A(g[0],g[1]),C(g[2],g[3]);
    auto cross=[&](M h){
       vector<M> opts;
       choose(A,~(block&h),13,0,[&](M v){opts.push_back(v);});
       if(opts.empty())return;
       M v=~0u;for(auto w:opts)v&=w;
        exacts+=opts.size();
        vector<pair<int,int>>ed;V req;req.fill(85);
        for(int idx=0;idx<4;idx++){
          int offset=(idx&1)*64+(idx<2)*32;
          for(int d=0;d<5;d++)for(M w=g[idx][d];w;w&=w-1){
            ed.push_back({offset+ins(countr_zero(w),d),d});req[d]--;}
        }
        for(int l=0;l<4;l++)for(M w=vector<M>{h,v,a,b}[l];w;w&=w-1)
          ed.push_back({countr_zero(w)+(l&1)*(l<2?32:64),l<2?6:5});
        assert(ed.size()==287+popcount(v));
        V p={0,1,2,3,4};
        do{
          vector<int>ids;
          for(int i=0;i<n;i++){
            bool ok=true;for(int d=0;d<5;d++)if(req[d]!=known[i].first[p[d]])ok=false;
            if(ok)ids.push_back(i);}
          if(ids.empty())continue;
          int y[128]={};
          auto move=[&](int d){return d<5?p[d]:d;};
          for(int x=1;x<128;x++)y[x]=y[x&(x-1)]|(1<<move(countr_zero((M)x)));
          for(int t=0;t<128;t++)if(!(t&32)){
            Sheet actual={};for(auto [x,d]:ed)edge(actual,y[x]^t,move(d));
            for(int i:ids){
              pairs+=opts.size();
              if(!reject(actual,known[i].second))for(M sel:opts){
                Sheet next=actual;
                for(M w=sel&~v;w;w&=w-1)edge(next,y[countr_zero(w)+32]^t,6);
                if(!reject(next,known[i].second)){cerr<<"FOUND "<<i<<" "<<z<<" "<<t<<endl;exit(4);}
              }
            }
          }
        }while(next_permutation(p.begin(),p.end()));
    };
    if(holes)cross(~holes);else choose(C,~0u,23,0,cross);
 }
 cout<<exacts<<" "<<pairs<<endl;
}
