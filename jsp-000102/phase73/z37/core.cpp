#include "../../phase72/bulk/common.hpp"
#define STEP 1
#include "../../phase73/near247/export.hpp"
struct Runner:Visit{
 using Visit::Visit; long emit=0;int minimum=32; std::ostream* out=nullptr;
 void push(W x){
   emit++;if(!out)return;
   mat[0][5]=mat[1][5]=0;
   for(W z=x;z;z&=z-1){
      int i=countr_zero(z),addr=i&31,j=1^(i>>5)^(popcount(U(addr))&1);
      mat[j][5]|=1u<<addr;
   }
   *out<<holes;
   for(auto a:mat)for(auto v:a)*out<<" "<<v;
   for(int d=0;d<5;d++)*out<<" "<<popcount(mat[0][d])+popcount(mat[1][d]);
   *out<<" 37\n";
 }
 void dfs(W free,W chosen){
    int need=37-popcount(chosen);if(need==0)return push(chosen);
    W open=core.exposed(free);
    int gap=(popcount(free)+popcount(open))/2-need;
    if(gap<0)return;
    if(open&&!gap){
       W bad=open;
       for(W t=open;t;t&=t-1)bad|=adj[countr_zero(t)];
       dfs(free&~bad,chosen|open);
       return;
    }
    if(popcount(chosen)>=minimum)return push(chosen);
    int deg=-1,k=-1;
    for(W t=free;t;t&=t-1){
       int j=countr_zero(t);int cost=popcount(adj[j]&free);
       if(cost>deg){deg=cost;k=j;}
    }
    W bit=1ull<<k;
    dfs(free^bit,chosen);dfs((free^bit)&~adj[k],chosen|bit);
 }
};
int main(int argc,char**argv){
 Data db(argv[1]);G low;
 ofstream rows;if(argc>5)rows.open(argv[5]);
 for(int ix=0;ix<209;ix++){
   for(auto &u:low)cin>>u;assert(cin);
   if(ix%atoi(argv[2]))continue;
   G raw=base.push(low);long all=0,n=0,better=0,total=0;
   for(auto [v,idx]:db.spec){
     if(v[5]!=23)continue;
     V cl=ordered(v);int c=(cl[5]==25?0:(cl[2]==21?1:2));
     if(c!=atoi(argv[3]))continue;
     for(int i=idx.first;i<idx.second;i++){
         all++;G &g=db.b[i];int m=matching(raw,g,27);
         if(m<=27){
             n++;better+=m<27;Runner q(raw,g);q.minimum=atoi(argv[4]);if(argc>5)q.out=&rows;
             q.dfs(~0ull,0);total+=q.emit;
         }
     }
   }
   cout<<ix<<" "<<all<<" "<<n<<" "<<better<<" "<<total<<endl;
 }
}
