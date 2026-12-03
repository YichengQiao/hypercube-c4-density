#include<bits/stdc++.h>
using namespace std;
using U=unsigned;using W=uint64_t;using G=array<U,6>;using V=array<int,6>;
using Map=map<V,int>;using Bank=map<V,vector<G>>;using Keep=map<V,set<G>>;
unsigned odd(int d,int slot){
    unsigned x=(slot&((1<<d)-1))|((slot>>d)<<(d+1));
    return (popcount(x)&1)?x:x^(1<<d);
}
V spectrum(G g){V q;for(int i=0;i<6;i++)q[i]=popcount(g[i]);return q;}
V sub(V a,V b){for(int i=0;i<6;i++)a[i]-=b[i];return a;}
V ordered(V v){sort(v.begin(),v.end());return v;}
struct Move{
  V p;uint8_t dest[6][32],inv[6][32];
  Move(V perm,int t):p(perm){
    int pts[64];
    for(int x=0;x<64;x++){pts[x]=t;for(int d=0;d<6;d++)if(x>>d&1)pts[x]^=1<<perm[d];}
    for(int i=0;i<6;i++){
      U all=0;
      for(int b=0;b<32;b++){
        int x=odd(i,b);U u=pts[x],v=pts[x^(1<<i)];
        assert((u^v)==(1u<<p[i]));
        int k=((popcount(u)&1)?u:v)&31;
        dest[i][b]=k;inv[i][k]=x&31;all|=1u<<k;
      }
      assert(all==~0u);
    }
  }
  G push(G src)const{
    G dst={};
    for(int i=0;i<6;i++){
      U v=0;for(U z=src[i];z;z&=z-1)v|=1u<<dest[i][countr_zero(z)];
      dst[p[i]]=v;
    }return dst;
  }
  G pull(G src)const{
    G dst={};
    for(int i=0;i<6;i++){
      U v=0;for(U z=src[p[i]];z;z&=z-1)v|=1u<<inv[i][countr_zero(z)];
      dst[i]=v;
    }return dst;
  }
};
const Move base({0,1,2,3,4,5},0);
template<int k>U flip(U s){
 if constexpr(k==5)return s;
 else {constexpr int d=1<<k;constexpr U b=UINT_MAX/(1+(1u<<d));return ((s&b)<<d)|((s>>d)&b);}
}
template<int k>void take(G g,U&u,U&v){U p=g[k]&u&flip<k>(v);u^=p;v^=flip<k>(p);}
template<int...k>int greedy(G g){
    U u=UINT_MAX,v=u;(take<k>(g,u,v),...);return 32-popcount(u);
}
G joint(G g,G h){for(int d=0;d<6;d++)g[d]&=h[d];return g;}
struct Graph{
 U adj[32]={};
 Graph(G g){
   for(int d=0;d<6;d++)for(U z=g[d];z;z&=z-1){
      int x=countr_zero(z);adj[x]|=1u<<(x^((1<<d)&31));
   }
 }
 // Return exposed sites of a matching. Stop early once its size exceeds lim.
 W exposed(W sites,int lim=32)const{
    U x=sites,y=sites>>32,left=x,right=y,avail;
    int mates[32];int m=0;
    for(U r=x;r;r&=r-1){
        int i=countr_zero(r);U p=adj[i]&right;if(!p)continue;
        int j=31-countl_zero(p);right^=1u<<j;left^=1u<<i;mates[j]=i;
        if(++m>lim)return (W(right)<<32)|left;
    }
    auto go=[&](auto&self,int i)->bool{
       while(U q=avail&adj[i]){
          int k=31-countl_zero(q);U bit=1u<<k;avail^=bit;
          if((right&bit)||self(self,mates[k])){right&=~bit;mates[k]=i;return true;}
       }
       return false;
    };
    for(U r=left;r;r&=r-1){
       int i=countr_zero(r);avail=y;
       if(go(go,i)){left^=1u<<i;if(++m>lim)break;}
    }
    return (W(right)<<32)|left;
 }
};
int matching(G a,G b,int limit){
   G s=joint(a,b);
   if(greedy<5,1,3,2,0,4>(s)>limit||greedy<4,0,2,3,1,5>(s)>limit)return limit+1;
   return 32-popcount(Graph(s).exposed(~0ull,limit))/2;
}
struct Sheet{
 G graph;W open;int cost;
 Sheet(G x,G near):graph(x){
    open=Graph(joint(x,near)).exposed(~0ull);
    cost=32-popcount(open)/2;
 }
};
int overall=43;
struct Checks{
    long tests=0,fit=0,room=0,failed=0;
    void check(const Sheet&x,const Sheet&y,W H){
       tests++;int s=overall-x.cost-y.cost;if(s<0)return;fit++;
       G g=joint(x.graph,y.graph);
       if(matching(g,g,28)>28)return;
       room++;
       W mask=~(H&x.open&y.open);int u=popcount(mask);
       if((u+popcount(Graph(g).exposed(mask)))/2+s<36)return;
       failed++;
    }
};

