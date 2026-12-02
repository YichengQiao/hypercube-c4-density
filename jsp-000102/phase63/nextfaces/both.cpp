// Exact containment between a 56-edge physical Q5 and a >=55-edge physical Q5.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef __BMI2__
#include <immintrin.h>
#endif
using namespace std;using U=uint64_t;
struct Graph{U lo,hi;};
static inline U extract(U x,U mask){
#ifdef __BMI2__
 return _pext_u64(x,mask);
#else
 U v=0,place=1;for(U s=mask;s;s&=s-1,place<<=1)if(x&(s&-s))v|=place;return v;
#endif
}
int main(){
 vector<pair<int,int>> edges;int id[32][32]{};
 for(int i=0;i<5;i++)for(int x=0;x<32;x++)if(!(x>>i&1)) {
     int y=x^(1<<i);id[x][y]=id[y][x]=edges.size();edges.emplace_back(x,y);}
 vector<pair<Graph,int>> reps;int n;cin>>n;
 for(int j=0;j<n;j++){int k;Graph g;cin>>k>>g.lo>>g.hi;reps.push_back({g,k});}
 array<int,5> p{0,1,2,3,4};vector<Graph> a,b;
 do{
    array<int,32> v{};for(int x=1;x<32;x++)v[x]=v[x&(x-1)]^(1<<p[countr_zero(unsigned(x))]);
    for(int t=0;t<32;t++){
       array<int,80> im{};for(int j=0;j<80;j++)im[j]=id[v[edges[j].first]^t][v[edges[j].second]^t];
       // Each byte of the edge word is transported independently under this isometry.
       Graph look[10][256]{};
       for(int j=0;j<10;j++)for(unsigned s=1;s<256;s++){
           auto g=look[j][s&(s-1)];int k=im[8*j+countr_zero(s)];
           if(k<64)g.lo|=U(1)<<k;else g.hi|=U(1)<<(k-64);look[j][s]=g;
       }
       for(auto pp:reps){Graph h{};auto g=pp.first;for(int j=0;j<10;j++){
           int w=(j<8?g.lo>>(8*j):g.hi>>(8*(j-8)))&255;h.lo|=look[j][w].lo;h.hi|=look[j][w].hi;}
           b.push_back(h);if(pp.second==56)a.push_back(h);}
    }
 }while(next_permutation(p.begin(),p.end()));
 assert(a.size()==11*3840&&b.size()==557*3840);
 constexpr U low[6]={0x5555555555555555ULL,0x3333333333333333ULL,0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,0x0000ffff0000ffffULL,0x00000000ffffffffULL};
 for(unsigned m;cin>>m;){
    Graph active{};for(int j=0;j<80;j++){auto [x,y]=edges[j];if((m>>x|m>>y)&1)continue;
       if(j<64)active.lo|=U(1)<<j;else active.hi|=U(1)<<(j-64);}
    int nl=popcount(active.lo),d=nl+popcount(active.hi);assert(d<=27);
    auto proj=[&](Graph g){return int(extract(g.lo,active.lo)|(extract(g.hi,active.hi)<<nl));};
    int full=(1<<d)-1;vector<U> sets(max(1,1<<max(0,d-6)));
    for(auto g:a){int k=proj(g);sets[k>>6]|=U(1)<<(k&63);}
    for(auto& w:sets)for(int i=0;i<min(d,6);i++)w|=(w&low[i])<<(1<<i);
    for(unsigned step=1;step<sets.size();step*=2)
        for(unsigned x=0;x<sets.size();x+=2*step)for(unsigned j=x;j<x+step;j++)sets[j+step]|=sets[j];
    bool yes=false;int visited=0;
    for(auto g:b){
        visited++;int k=full^proj(g);
        if(!(sets[k>>6]>>(k&63)&1))continue;
        auto h=find_if(a.begin(),a.end(),[&](auto G){return !(proj(G)&~k);});assert(h!=a.end());yes=true;
        cout<<m<<" YES "<<d<<' '<<visited<<' '<<h->lo<<' '<<h->hi<<' '<<g.lo<<' '<<g.hi<<'\n';break;
    }
    if(!yes)cout<<m<<" NONE "<<d<<' '<<visited<<'\n';
 }
}
