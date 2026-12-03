#include<bits/stdc++.h>
using namespace std;
using W=uint64_t;using U=unsigned;using G=array<W,7>;
int sl(int x,int d){return ((x>>(d+1))<<d)|(x&((1<<d)-1));}
int add(int p,int d,int b){return p+((p>>d)<<d)+(b<<d);}
bool on(G g,int x,int d){return g[d]>>sl(x,d)&1;}
int size(G g){int n=0;for(auto u:g)n+=popcount(u);return n;}
vector<G> variants(G g,int a,int b,int base){
   int v[4]={base,base^(1<<a),base^(1<<b),base^(1<<a)^(1<<b)};
   array<int,5>ds;int l=0;for(int j=0;j<7;j++)if(j!=a&&j!=b)ds[l++]=j;
   int bit[4][2],cross[4][2];pair<int,int>where[24];U old=0;
   auto setedge=[&](int i,int x,int d){
       where[i]={d,sl(x,d)};old|=U(on(g,x,d))<<i;
   };
   int best[4][32];U ways[4][32];U valid[4];
   for(int u=0;u<4;u++){
      int x=v[u];int adj[5]={};
      for(int j=0;j<2;j++){
         int i=j?2+(u&1):u/2,d=j?b:a;
         bit[u][j]=1<<i;cross[u][j]=0;setedge(20+i,x,d);
         for(int r=0;r<5;r++)if(on(g,x^(1<<ds[r]),d))cross[u][j]|=1<<r;
      }
      for(int r=0;r<5;r++){
         setedge(5*u+r,x,ds[r]);
         for(int t=r+1;t<5;t++)
          if(on(g,x^(1<<ds[r]),ds[t])&&on(g,x^(1<<ds[t]),ds[r]))adj[r]|=1<<t;
      }
      valid[u]=0;U ok=0;
      for(U s=0;s<32;s++){
         bool good=true;
         for(int r=0;r<5;r++)if((s>>r&1)&&(adj[r]&s))good=false;
         if(good)ok|=1u<<s;
      }
      for(U t=0;t<32;t++){
         int k=-1;U win=0;
         for(U h=ok;h;h&=h-1){
            U z=countr_zero(h);if(z&t)continue;
            int m=popcount(z);
            if(m>k){k=m;win=0;}
            if(m==k)win|=1u<<z;
         }
         best[u][t]=k;ways[u][t]=win;valid[u]|=win;
      }
   }
   int need=popcount(old)-3;
   vector<G>res{g};
   for(U mask=0;mask<15;mask++){
      int deg[4],S[4]={};
      array<int,4>order{0,1,2,3};
      for(int h=0;h<4;h++)deg[h]=popcount(mask&U(bit[h][0]|bit[h][1]));
      sort(order.begin(),order.end(),[&](int x,int y){return deg[x]>deg[y];});
      auto go=[&](auto &self,int depth,int score,int chosen,U data)->void{
         if(depth==4){
            if(score<need||data==old)return;
            int loss=popcount(old)-score;
            if(loss>0){
                // Can an equally good solution with strictly more horizontal edges
                // be reached by restoring g and deleting at most loss joining sites?
                U diff=old&~data;
                for(U k=0;k<16;k++)if(popcount(k)==loss){
                    U cover=0;
                    for(int h=0;h<4;h++)if(k>>h&1)
                      cover|=(31u<<(5*h))|(U(bit[h][0]|bit[h][1])<<20);
                    if(!(diff&~cover))return;
                }
            }
            for(int h=0;h<4;h++){
               int t0=cross[h][0]&S[h^1],t1=cross[h][1]&S[h^2];
               int best3=max({best[h][0],1+best[h][t0],1+best[h][t1]});
               if((mask|bit[h][0]|bit[h][1])!=15)best3=max(best3,2+best[h][t0|t1]);
               if(popcount(U(S[h]))+deg[h]<best3)return;
            }
            G s=g;
            for(U z=data^old;z;z&=z-1){auto [d,r]=where[countr_zero(z)];s[d]^=1ull<<r;}
            res.push_back(s);return;
         }
         int u=order[depth],ban=0,potential=0,upper=0;
         for(int j=depth+1;j<4;j++)upper+=best[order[j]][0];
         for(int r=0;r<2;r++)if(mask&bit[u][r]){
            int w=u^(1<<r);
            if(chosen>>w&1)ban|=S[w]&cross[u][r];
            else potential|=cross[u][r];
         }
         int least=max({need-score-upper,best[u][ban|potential],best[u][0]-deg[u]});
         U candidates=potential?valid[u]:ways[u][ban];
         for(;candidates;candidates&=candidates-1){
            int k=countr_zero(candidates);
            if((k&ban)||popcount(U(k))<least)continue;
            S[u]=k;
            self(self,depth+1,score+popcount(U(k)),chosen|(1<<u),data|(k<<(5*u)));
         }
      };
      go(go,0,popcount(mask),0,mask<<20);
   }
   return res;
}
struct Bank{
   G g{};set<G>v;
   void get(){
      for(int i=0;i<7;i++)for(int j=0;j<i;j++)for(int x=0;x<128;x++)if(!(x>>i&1||x>>j&1))
       for(G a:variants(g,j,i,x))v.insert(a);
   }
};
void run(Bank &a,Bank&b,int d);
int main(int argc,char**argv){
   assert(argc==2);int k=atoi(argv[1]);vector<pair<int,int>>edges;
   int u,v;while(cin>>u>>v){assert(u<v&&has_single_bit(unsigned(u^v)));edges.emplace_back(u,v);}
   for(int i=0;i<k;i++){
     Bank a[2];
     for(auto [x,y]:edges)if((x^y)!=(1<<i)){
       int lo=sl(x,i);int dir=countr_zero(U(lo^sl(y,i)));
       a[(x>>i)&1].g[dir]|=1ull<<sl(lo,dir);
     }
     a[0].get();a[1].get();run(a[0],a[1],i);
   }
}
