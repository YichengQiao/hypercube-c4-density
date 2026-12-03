#define main pair_old
#include "pair.cpp"
#undef main
#include <numeric>
int main(int argc,char**argv){
 FILE*f=fopen(argv[1],"rb");assert(f);int nk;assert(scanf("%d",&nk)==1);sc.resize(nk);
 for(auto&t:sc){t.resize(65536);assert(fread(t.data(),1,t.size(),f)==t.size());}fclose(f);
 int n;assert(scanf("%d",&n)==1);while(n--){int id,nc;assert(scanf("%d%d",&id,&nc)==2);vector<P>cs(nc);
 for(auto&r:cs){assert(scanf("%d",&r.s)==1);for(auto&m:r.cells){assert(scanf("%d%d",&m.id,&m.c)==2);for(auto&x:m.pos)assert(scanf("%d",&x)==1);}}
 vector<array<int,8>> fees(nc);for(int i=0;i<nc;i++)fees[i].fill(cs[i].s);
 for(int i=0;i<nc;i++)for(int j=i+1;j<nc;j++){
     int c[8][8];for(int u=0;u<8;u++)for(int v=0;v<8;v++)c[u][v]=charge(cs[i].cells[u],cs[j].cells[v]);
     int need=cs[i].s+cs[j].s;array<int,256> dp{};for(unsigned m=1;m<256;m++){int u=popcount(m)-1;
       for(unsigned t=m;t;t&=t-1){int v=countr_zero(t);dp[m]=max(dp[m],dp[m^(1<<v)]+c[u][v]);}}
     assert(dp[255]<=need);if(dp[255]!=need)continue;
     array<int,8>p;iota(p.begin(),p.end(),0);
     do{int z=0;for(int u=0;u<8;u++)z+=c[u][p[u]];if(z!=need)continue;
       for(int u=0;u<8;u++){int v=p[u];fees[i][u]=min(fees[i][u],c[u][v]);fees[j][v]=min(fees[j][v],c[u][v]);}
     }while(next_permutation(p.begin(),p.end()));
 }
 printf("%d",id);for(const auto&r:fees)for(int x:r)printf(" %d",x);printf("\n");}
}
