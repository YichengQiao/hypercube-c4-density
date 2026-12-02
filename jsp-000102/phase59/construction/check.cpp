// Independent physical verifier. Edge labels use eight times the low endpoint plus axis.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Mat=array<array<long long,128>,128>;
constexpr int den=65536;
using Pair=array<int,2>;
vector<int> I,O;
vector<Pair> physical;
vector<array<int,4>> sq;
vector<int> ids;
struct Graph {
    array<bool,1024> edge{};
    vector<Pair> links;
};
Graph getgraph(){
    Graph g;
    for(int j=0;j<299;j++){
        int x,z;cin>>x>>z;int d=countr_zero(unsigned(x^z));
        assert(x<z&&z<128&&popcount(unsigned(x^z))==1&&!g.edge[8*x+d]);
        g.edge[8*x+d]=true;g.links.push_back({x,z});
    }
    for(auto q:sq)assert(!(g.edge[q[0]]&&g.edge[q[1]]&&g.edge[q[2]]&&g.edge[q[3]]));
    return g;
}
array<int,3> certificate(const Graph& g,bool initial,vector<long long>& best){
    int c;cin>>c;
    array<long long,1024> r;r.fill(den);
    array<bool,672> seen{};
    long long k=0;
    while(c--){
        int f,z;cin>>f>>z;assert(0<=f&&f<672&&z>0&&!seen[f]);seen[f]=true;
        for(int e:sq[f])r[e]-=z;
        k+=3LL*z;
    }
    Mat w{};
    for(size_t i=0;i<physical.size();i++){
        auto [a,b]=physical[i];int e=ids[i];
        long long rem=max(0LL,r[e]);k+=rem;
        if(g.edge[e])w[a][b]=w[b][a]=rem;
    }
    array<long long,128> d{};
    for(int v=0;v<128;v++)for(int x:I)d[v]+=w[v][x];
    long long internal=0;
    for(int x:I)internal+=d[x];
    assert(internal%2==0);k-=internal/2;
    array<long long,3> maxima{};
    int count=0;
    for(int x:O){auto u=k-d[x];maxima[0]=max(maxima[0],u);best[count]=min(best[count],u);count++;}
    for(int v:I){
        auto left=k+d[v];
        for(size_t ti=0;ti<O.size();ti++)
          for(size_t tj=ti+1;tj<O.size();tj++){
            int a=O[ti],b=O[tj];
            auto u=left-(d[a]-w[a][v])-(d[b]-w[b][v])-w[a][b];
            maxima[1]=max(maxima[1],u);best[count]=min(best[count],u);count++;
        }
    }
    assert(count==79508);
    if(initial)for(size_t i=0;i<I.size();i++)for(size_t j=i+1;j<I.size();j++){
        int a=I[i],b=I[j];
        array<long long,44> fixed{};
        for(size_t h=0;h<O.size();h++)fixed[h]=d[O[h]]-w[O[h]][a]-w[O[h]][b];
        nth_element(fixed.begin(),fixed.begin()+3,fixed.end());
        auto u=k+d[a]+d[b]-w[a][b]-fixed[0]-fixed[1]-fixed[2];maxima[2]=max(maxima[2],u);
    }
    return {int(maxima[0]/den),int(maxima[1]/den),int(maxima[2]/den)};
}
struct Bip {
    array<vector<Pair>,128> adj;
    vector<int> nodes;
    int ne=0;
    Bip(const Graph& L,const Graph& U) {
        for(auto [x,y]:L.links){
            int e=8*x+countr_zero(unsigned(x^y));if(!U.edge[e])continue;
            if(popcount(unsigned(x))&1)swap(x,y);
            if(adj[x].empty())nodes.push_back(x);
            adj[x].push_back({y,ne++});
        }
    }
    int match(int skip1,int skip2,int threshold){
        array<int,128> right;right.fill(-1);
        array<int,128> seen{};
        int tick=0,n=0;
        auto dfs=[&](auto&& self,int x)->bool{
            for(auto [y,e]:adj[x]){
                if(e==skip1||e==skip2||seen[y]==tick)continue;
                seen[y]=tick;
                if(right[y]==-1||self(self,right[y])){right[y]=x;return true;}
            }
            return false;
        };
        for(int x:nodes){
            ++tick;if(dfs(dfs,x)&&++n==threshold)return n;
        }
        return n;
    }
};
int main(){
    for(int x=0;x<128;x++)for(int i=0;i<7;i++)if(!(x&(1<<i))){
        physical.push_back({x,x+(1<<i)});ids.push_back(8*x+i);
        for(int j=i+1;j<7;j++)if(!(x&(1<<j)))
            sq.push_back({8*x+i,8*x+j,8*(x+(1<<i))+j,8*(x+(1<<j))+i});
    }
    assert(physical.size()==448&&sq.size()==672);
    for(int x=0;x<128;x++){int b;cin>>b;(b?I:O).push_back(x);}assert(I.size()==84&&O.size()==44);
    array<vector<Graph>,2> layers;
    for(int s=0;s<2;s++)for(int i=0;i<(s?87:46);i++)layers[s].push_back(getgraph());
    array<int,3> floors{};
    int n;cin>>n;assert(n==131);
    for(int l=0;l<n;l++){
        int s,i,prices;cin>>s>>i>>prices;
        assert(s==int(l>=45)&&i==(l<45?l+1:l-44));
        vector<long long> best(79508,1LL<<58);
        auto first=certificate(layers[s][i],true,best);
        for(int j=0;j<3;j++){int t;cin>>t;assert(t==first[j]);}
        floors[2]+=first[2]<=298;
        for(int p=1;p<prices;p++)certificate(layers[s][i],false,best);
        if(*max_element(best.begin(),best.begin()+44)<299LL*den)floors[0]++;
        if(*max_element(best.begin()+44,best.end())<299LL*den)floors[1]++;
    }
    array<int,3> counts{};
    long long allpairs=0;
    for(int i=0;i<46;i++)for(int j=0;j<87;j++)if(i||j){
        Bip g(layers[0][i],layers[1][j]);
        int m=g.match(-1,-1,46);assert(m>=44);counts[m-44]++;
        if(m>=46)continue;
        // Test every unordered pair of actual common edges, without any matching-root choice.
        for(int a=0;a<g.ne;a++)for(int b=0;b<a;b++){
            allpairs++;assert(g.match(a,b,44)==44);
        }
    }
    cout<<floors[0]<<' '<<floors[1]<<' '<<floors[2]<<' '
        <<counts[0]<<' '<<counts[1]<<' '<<counts[2]<<' '<<allpairs<<'\n';
}
