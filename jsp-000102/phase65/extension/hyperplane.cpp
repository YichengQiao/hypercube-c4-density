#include <array>
#include <cstdio>
#include <cassert>
#include <bit>
#include <vector>
#include <algorithm>
#include <cinttypes>
using namespace std;
using W=uint64_t;
struct Cell {int key;vector<int> xs; W mask;};
struct Group {int target;vector<Cell> cells;};
vector<vector<int>> prices;
struct Pack{array<W,65536> word{};vector<int> weight[15]; };
#ifdef __BMI2__
#include <immintrin.h>
unsigned compact(W x,W p){return _pext_u64(x,p);}
#else
unsigned compact(W x,W p){unsigned j=0,z=0;while(p){W b=p&-p;if(x&b)z|=1<<j;j++;p^=b;}return z;}
#endif
struct ConditionalCell { W gate; std::array<unsigned char,16> cap{}; };
struct ConditionalRow { int need; std::vector<ConditionalCell> items; };
int perm(int x,int k,int side){
 if(((x^(x>>k))&1)!=0)x^=(1|(1<<k));
 return x^(side?2:0);
}
int main(int argc,char**argv){
 int n;assert(scanf("%d",&n)==1);prices.resize(n);
 for(auto&r:prices){int z;assert(scanf("%d",&z)==1);r.resize(z);for(int&v:r)assert(scanf("%d",&v)==1);}
 int i,t;assert(scanf("%d%d",&i,&t)==2&&i==-1);vector<Group> groups(t);
 for(auto&g:groups){int nc;assert(scanf("%d%d",&g.target,&nc)==2);g.cells.resize(nc);
  for(auto&c:g.cells){int d;assert(scanf("%d%d",&c.key,&d)==2);c.xs.resize(d);c.mask=0;for(auto&v:c.xs){assert(scanf("%d",&v)==1);c.mask|=W(1)<<v;}assert(is_sorted(c.xs.begin(),c.xs.end()));}}
 Pack m[2];W masks[2]={};int xc[2][16],lens[2]={};
 for(int x=0;x<64;x++)if(popcount(unsigned(x&62))%2==0){
  int s=x&1;xc[s][lens[s]++]=x;masks[s]|=W(1)<<x;
 }
 assert(lens[0]==16&&lens[1]==16);
 for(int s:{0,1})for(unsigned t=0;t<65536;t++){
  if(t)m[s].word[t]=m[s].word[t&(t-1)]|(W(1)<<xc[s][countr_zero(t)]);
  int w=popcount(t);if(w<=14)m[s].weight[w].push_back(t);
 }
 vector<vector<int>> lo,hi;vector<Group> crossing;
 for(auto&g:groups){
  bool separate=true;for(auto&c:g.cells)if((masks[0]&c.mask)&&(masks[1]&c.mask))separate=false;
  if(!separate){crossing.push_back(g);continue;}
  lo.emplace_back(65536,-g.target);hi.emplace_back(65536,0);
  for(auto&c:g.cells){
   int s=bool(c.mask&masks[1]);auto&tab=s?hi.back():lo.back();
   for(int v=0;v<65536;v++)tab[v]+=prices[c.key][compact(m[s].word[v],c.mask)];
  }
 }
 sort(crossing.begin(),crossing.end(),[](auto&a,auto&b){return a.cells.size()<b.cells.size();});
 vector<W> okmasks;long long total=0,separate=0,all=0;
 for(int lowweight=0;lowweight<=14;lowweight++){
  auto&l=m[0].weight[lowweight];auto&u=m[1].weight[14-lowweight];int nw=(u.size()+63)/64;total+=int64_t(l.size())*u.size();
  vector<vector<vector<W>>> filter(lo.size());
  for(unsigned r=0;r<lo.size();r++){
   int high=0;for(int v:u)high=max(high,hi[r][v]);filter[r].resize(high+2,vector<W>(nw,0));
   for(unsigned i=0;i<u.size();i++)filter[r][hi[r][u[i]]][i/64]|=W(1)<<(i%64);
   for(int j=high-1;j>=0;j--)for(int z=0;z<nw;z++)filter[r][j][z]|=filter[r][j+1][z];
  }
  vector<W> feasible(nw);for(int v:l){fill(feasible.begin(),feasible.end(),~W(0));
   for(unsigned r=0;r<lo.size();r++){int need=clamp(-lo[r][v],0,int(filter[r].size()-1));
    auto&c=filter[r][need];for(int z=0;z<nw;z++)feasible[z]&=c[z];}
   for(int z=0;z<nw;z++)for(W pool=feasible[z];pool;pool&=pool-1){
    int other=u[z*64+countr_zero(pool)];W w=m[0].word[v]|m[1].word[other];separate++;
    bool ok=true;for(auto&g:crossing){
     int sum=0;for(auto&c:g.cells)sum+=prices[c.key][compact(w,c.mask)];
     if(sum<g.target){ok=false;break;}
    }
    if(ok){all++;okmasks.push_back(w);}
   }
  }
 }
 printf("front %zu %zu %lld %lld %lld\n",lo.size(),crossing.size(),total,separate,all);
 FILE *saved=argc>2?fopen(argv[2],"w"):nullptr;assert(argc<=2||saved);
 int root;
 while(scanf("%d%d",&root,&t)==2){
  vector<Group> original(t);
  for(auto&g:original){int nc;assert(scanf("%d%d",&g.target,&nc)==2);g.cells.resize(nc);
   for(auto&c:g.cells){int n;assert(scanf("%d%d",&c.key,&n)==2);c.xs.resize(n);for(auto&v:c.xs)assert(scanf("%d",&v)==1);}}
  if(argc>1&&atoi(argv[1])>=0&&atoi(argv[1])!=root)continue;
  for(int k=0;k<3;k++)for(int side=0;side<2;side++){
   vector<ConditionalRow> tests;
   for(auto&g:original){
    ConditionalRow test{g.target,{}};
    for(auto&c:g.cells){
     ConditionalCell item{};vector<pair<int,int>> sites;
     for(unsigned j=0;j<c.xs.size();j++){
      int y=perm(c.xs[j],k,side);
      if(popcount(unsigned(y&62))%2==0){sites.emplace_back(y,j);item.gate |=W(1)<<y;}
     }
     assert(sites.size()==4);sort(sites.begin(),sites.end());
     for(int x=0;x<16;x++){int label=0;for(int q=0;q<4;q++)if(x&(1<<q))label|=1<<sites[q].second;
      item.cap[x]=prices[c.key][label];}
     test.items.push_back(item);
    }tests.push_back(std::move(test));
   }
   auto pass=[](const ConditionalRow&g,W w){int sum=-g.need;for(auto&c:g.items)sum+=c.cap[compact(w,c.gate)];return sum;};
   auto density=[&](const ConditionalRow&g){int ct=0;for(size_t j=0;j<okmasks.size();j+=973)ct+=pass(g,okmasks[j])>=0;return ct;};
   vector<pair<int,int>> priority;for(unsigned i=0;i<tests.size();i++)priority.emplace_back(density(tests[i]),i);
   sort(priority.begin(),priority.end());int count=0;array<int,12> hist{};W example=0;
   for(W w:okmasks){int gap=100;for(auto[rank,j]:priority){gap=min(gap,pass(tests[j],w));if(gap<0)break;}
    if(gap>=0){count++;hist.at(gap)++;example=w;
     if(saved && (argc<=3 || atoi(argv[3])<=root)){W real=0;for(W xs=w;xs;xs&=xs-1){
      int x=countr_zero(xs)^(side?2:0);
      int y=perm(x,k,0);real|=W(1)<<y;
     }fprintf(saved,"%d %016" PRIx64 " %d\n",root,real,gap);}}}
   printf("root %d %d %d %d %016" PRIx64,root,k,side,count,example);for(auto h:hist)printf(" %d",h);printf("\n");fflush(stdout);
  }
 }
}
