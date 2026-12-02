// A position stores a vertex cover of size 43; minimize the number of uncovered common edges.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
uint64_t rng=0x6185dc004146819aULL;
uint64_t rnd(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
int main(){
 int n;cin>>n;
 for(int row=0;row<n;row++){
    int m;cin>>m;array<vector<int>,128> adj;vector<array<int,2>> edges;
    for(int i=0;i<m;i++){int x,y;cin>>x>>y;adj[x].push_back(y);adj[y].push_back(x);edges.push_back({x,y});}
    int best=m;array<int,128> bestx{};
    for(int rep=0;rep<26;rep++){
        array<int,128> order{},at{},deg{};iota(order.begin(),order.end(),0);
        for(int k=127;k;k--)swap(order[rnd()%(k+1)],order[k]);
        // After the first independent starts, seed alternating runs at the current incumbent.
        if(rep>2&&rep%3)sort(order.begin(),order.end(),[&](int a,int b){return bestx[a]>bestx[b];});
        for(int k=0;k<128;k++)at[order[k]]=k;
        int cost=0;
        for(auto [x,y]:edges){cost+=(at[x]>=43&&at[y]>=43);deg[x]+=at[y]>=43;deg[y]+=at[x]>=43;}
        for(int step=0;step<27000;step++){
            int ai=rnd()%43,bi=43+rnd()%85,a=order[ai],b=order[bi];
            int delta=deg[a]-deg[b]-(find(adj[a].begin(),adj[a].end(),b)!=adj[a].end());
            if(delta>0){
                int q=step/4500;unsigned cap=delta==1?16000:delta==2?3800:delta==3?700:50;
                cap/=(1+q*q);
                if(q==5 || (rnd()&65535)>=cap)continue;
            }
            cost+=delta;for(int v:adj[a])deg[v]++;for(int v:adj[b])deg[v]--;
            swap(order[ai],order[bi]);swap(at[a],at[b]);
            if(cost<best){
                best=cost;for(int x=0;x<128;x++)bestx[x]=at[x]<43;
                if(best==9)break;
            }
        }
        if(best==9)break;
    }
    cout<<best<<' ';for(int x=0;x<128;x++)cout<<(1-bestx[x]);cout<<'\n';
 }
}
