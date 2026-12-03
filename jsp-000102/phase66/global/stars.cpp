#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using namespace std;
using U=uint64_t;
struct Candidate {int v,m; U q;};
vector<Candidate> rows;
vector<int> choices[40];
int fro[32];
int stars[32];
int rootflag;
long long nodes, leaves;
map<array<int,4>, long long> hist;
void visit(U cover, int n5, int n4, int n3){
  ++nodes;
  if (cover == (U(1)<<40)-1){
    int root2=0;
    for(int v=0;v<32;v++) if(stars[v]==31) root2 |= 1;
    ++leaves; hist[{n5,n4,n3,root2}]++;
    return;
  }
  int z=countr_zero(~cover);
  for(int id:choices[z]){
    auto [v,m,q]=rows[id];
    if(stars[v] || (cover&q)) continue;
    bool ok=true;
    for(int b=m;b && ok;b&=b-1) {
      int i=b&-b;
      for(int h=b^i;h && ok;h&=h-1){int pair=i|(h&-h);if((stars[v^pair]&pair)==pair)ok=false;}
    }
    if(!ok)continue;
    stars[v]=m;
    int w=popcount((unsigned)m);
    visit(cover|q,n5+(w==5),n4+(w==4),n3+(w==3));
    stars[v]=0;
  }
}
int main(){
  vector<pair<int,int>> cells;
  for(int t=0;t<32;t++)if(popcount(unsigned(t))==3)
    for(int x=0;x<32;x++)if(!(x&t))cells.push_back({t,x});
  assert(cells.size()==40);
  for(int v=0;v<32;v++)if(popcount(unsigned(v))%2==0)
    for(int m=1;m<32;m++)if(popcount(unsigned(m))>=3){
      U q=0;for(int i=0;i<40;i++){auto[t,x]=cells[i];if((v&~t)==x && (m&t)==t)q|=U(1)<<i;}
      int id=rows.size();rows.push_back({v,m,q});
      for(U u=q;u;u&=u-1)choices[countr_zero(u)].push_back(id);
    }
  visit(0,0,0,0);
  printf("nodes %lld, packings %lld\n",nodes,leaves);
  for(auto [h,c]:hist)printf("%d %d %d %lld\n",h[0],h[1],h[2],c);
}

