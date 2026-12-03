#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using Word=__uint128_t;
using Int=unsigned long long;
int lo[80],hi[80],idx[32][5];std::vector<std::array<int,4>> squares;
void cube(){
 int e=0;for(int a=0;a<5;a++)for(int x=0;x<32;x++)if(!(x>>a&1)){
  idx[x][a]=idx[x^(1<<a)][a]=e;lo[e]=x;hi[e++]=x^(1<<a);
 }
 for(int a=0;a<5;a++)for(int b=0;b<a;b++)for(int x=0;x<32;x++)if(!(x&((1<<a)|(1<<b))))
  squares.push_back({idx[x][a],idx[x][b],idx[x^(1<<a)][b],idx[x^(1<<b)][a]});
}
Word getword(){Int l,h;assert(scanf("%llu%llu",&l,&h)==2);return (Word(h)<<64)|l;}
struct Graph{
 std::array<unsigned,16> nb{};
 explicit Graph(Word w){for(int e=0;e<80;e++)if(w>>e&1){int x=lo[e],y=hi[e];if(std::popcount(unsigned(x))&1)std::swap(x,y);nb[x>>1]|=1u<<(y>>1);}}
};
int match(const Graph&a,const Graph&b){
 std::array<int,16> other;other.fill(-1);int count=0;
 for(int u=0;u<16;u++){
  unsigned seen=0;
  auto aug=[&](auto&&rec,int v)->bool{
   unsigned adj=a.nb[v]&b.nb[v]&~seen;
   while(adj){int r=std::countr_zero(adj);seen|=1u<<r;
    if(other[r]<0||rec(rec,other[r])){other[r]=v;return true;}
    adj&=~seen;
   }return false;
  };
  count+=aug(aug,u);
 }
 return count;
}
void totals(Word must){
 std::array<int,80> cls,side;cls.fill(-1);side.fill(0);
 std::array<std::vector<int>,80> adj;std::vector<std::array<int,4>> quartets;
 for(auto sq:squares){std::vector<int> free;for(int e:sq)if(!(must>>e&1))free.push_back(e);
  if(free.size()==2){int i=free[0],j=free[1];adj[i].push_back(j);adj[j].push_back(i);}
  else{assert(free.size()==4);quartets.push_back(sq);}}
 std::vector<Word> red,blue;
 for(int i=0;i<80;i++)if(!(must>>i&1)&&cls[i]<0){
  int id=red.size();red.push_back(0);blue.push_back(0);std::vector<int> q{i};cls[i]=id;
  for(size_t j=0;j<q.size();j++){
   int e=q[j];(side[e]?red:blue)[id]|=Word(1)<<e;
   for(int z:adj[e]){if(cls[z]<0){cls[z]=id;side[z]=1-side[e];q.push_back(z);}
                    else assert(cls[z]==id&&side[z]!=side[e]);}
  }
 }
 assert(red.size()==24);
 std::vector<std::vector<std::pair<unsigned,unsigned>>> avoid(24);
 for(auto q:quartets){unsigned touched=0,yes=0,no=0;
  for(int e:q){touched|=1<<cls[e];(side[e]?yes:no)|=1<<cls[e];}
  if(yes&no)continue;
  int last=std::bit_width(touched)-1;avoid[last].push_back({touched,yes});avoid[last].push_back({touched,no});
 }
 std::array<long long,81> hist{};long long visited=0;
 auto dfs=[&](auto&&rec,unsigned m,int i,Word w)->void{
  visited++;if(i==24){++hist[std::popcount((Int)w)+std::popcount((Int)(w>>64))];return;}
  for(int s=0;s<=1;s++){unsigned nm=m|(s<<i);bool ok=true;for(auto [mask,ban]:avoid[i])if((nm&mask)==ban){ok=false;break;}
   if(ok)rec(rec,nm,i+1,w|(s?red:blue)[i]);}
 };
 dfs(dfs,0,0,must);printf("color %zu %lld",red.size(),visited);
 for(int i=0;i<=80;i++)printf(" %lld",hist[i]);puts("");
}
int main(){
 cube();int n,k;assert(scanf("%d%d",&n,&k)==2);std::vector<Graph> far;
 for(int i=0;i<n;i++)far.emplace_back(getword());
 for(int i=0;i<k;i++){
  Graph a(getword());std::vector<int> m(n);std::array<unsigned,17>cnt{};
  for(int j=0;j<n;j++){m[j]=match(a,far[j]);cnt[m[j]]++;}
  int mn=*std::min_element(m.begin(),m.end());
  printf("row %d %d",i,mn);for(auto q:cnt)printf(" %d",q);
  for(int j=0;j<n;j++)if(m[j]==mn)printf(" %d",j);puts("");
 }
 unsigned holes;assert(scanf("%u",&holes)==1);Word must=0;
 for(int i=0;i<80;i++)if(((holes>>lo[i])|(holes>>hi[i]))&1)must|=Word(1)<<i;
 totals(must);
}
