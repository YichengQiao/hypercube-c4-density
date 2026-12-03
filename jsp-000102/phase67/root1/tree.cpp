#define main reference_matching_main
#include "pair.cpp"
#undef main
#include <numeric>
struct Interface{
 int width=0,mask=0;array<unsigned char,256> lo{},hi{};
 Interface(const M&from,const M&to){
     vector<pair<int,int>> p;for(int i=0;i<16;i++)if(find(to.pos.begin(),to.pos.end(),from.pos[i])!=to.pos.end())p.push_back({from.pos[i],i});
     sort(p.begin(),p.end());width=p.size();assert(width<=8);
     for(int j=0;j<width;j++){int x=p[j].second;mask|=1<<x;
         for(int b=0;b<256;b++)if(b>>(x%8)&1)(x<8?lo[b]:hi[b])|=1<<j;}
 }
 int get(int x)const{return lo[x&255]|hi[x>>8];}
};
int lower(const P&a,const P&b,int& called){
 const M* m[16];for(int i=0;i<8;i++){m[i]=&a.cells[i];m[i+8]=&b.cells[i];}
 vector<tuple<int,int,int>> edges;int C[8][8]{};
 for(int i=0;i<8;i++)for(int j=8;j<16;j++){
     bool touch=false;for(int x:m[i]->pos)for(int y:m[j]->pos)if(x==y)touch=true;
     if(touch){C[i][j-8]=charge(*m[i],*m[j]);edges.emplace_back(-C[i][j-8],i,j);}
 }
 array<int,256> dp{};for(unsigned v=1;v<256;v++){int i=popcount(v)-1;for(unsigned z=v;z;z&=z-1){int j=countr_zero(z);dp[v]=max(dp[v],dp[v^(1<<j)]+C[i][j]);}}
 int best=dp[255];if(best<a.s+b.s-1)return best;
 ++called;
 for(int mode=0;mode<2;mode++){
     sort(edges.begin(),edges.end(),[&](auto x,auto y){auto [p,i,j]=x;auto [q,r,s]=y;
         return make_tuple(p,mode?((i*17+j*5)%23):i,j)<make_tuple(q,mode?((r*17+s*5)%23):r,s);});
     array<int,16> ds; iota(ds.begin(),ds.end(),0);
     auto par=[&](int v){while(ds[v]!=v)v=ds[v];return v;};
     vector<int> g[16];for(auto [c,u,v]:edges)if(par(u)!=par(v)){ds[par(u)]=par(v);g[u].push_back(v);g[v].push_back(u);}
     auto calc=[&](auto&& self,int u,int parent)->vector<int>{
         vector<pair<Interface,vector<int>>> children;
         for(int v:g[u])if(v!=parent){auto score=self(self,v,u);children.emplace_back(Interface(*m[u],*m[v]),move(score));}
         const auto&table=sc[m[u]->id];
         if(parent<0){
             if(children.empty())return {m[u]->c};
             int z=0;for(int x=0;x<65536;x++){int y=table[x];for(auto&t:children)y+=t.second[t.first.get(x)];z=max(z,y);}return {z};
         }
         Interface send(*m[u],*m[parent]);vector<int>ret(1<<send.width);
         if(children.empty()){
             const V&orig=priceProjection(*m[u],send.mask);
             for(unsigned x=0;x<65536;x++)if(!(x&~send.mask))ret[send.get(x)]=orig[compress(x,send.mask)];
         }else for(int x=0;x<65536;x++){int y=table[x];for(auto& t:children)y+=t.second[t.first.get(x)];
             int p=send.get(x);ret[p]=max(ret[p],y);}
         return ret;
     };
     int maxsum=0,capSum=0;for(int u=0;u<16;u++){capSum+=m[u]->c;if(par(u)==u)maxsum+=calc(calc,u,-1)[0];}
     best=max(best,capSum-maxsum);if(best>a.s+b.s)return best;
 }return best;
}
int main(int argc,char**argv){
 auto*f=fopen(argv[1],"rb");assert(f);int nk;assert(scanf("%d",&nk)==1);sc.resize(nk);
 for(auto&t:sc){t.resize(65536);assert(fread(t.data(),1,t.size(),f)==t.size());}fclose(f);
 int n;assert(scanf("%d",&n)==1);while(n--){int id,nc;assert(scanf("%d%d",&id,&nc)==2);vector<P>cs(nc);
 for(auto&r:cs){assert(scanf("%d",&r.s)==1);for(auto&m:r.cells){assert(scanf("%d%d",&m.id,&m.c)==2);for(auto&x:m.pos)assert(scanf("%d",&x)==1);}}
 int best=-1000,ch=0;for(int i=0;i<nc&&best<=0;i++)for(int j=i+1;j<nc&&best<=0;j++)best=max(best,lower(cs[i],cs[j],ch)-cs[i].s-cs[j].s);
 printf("%d %d %d\n",id,best,ch);}
}
