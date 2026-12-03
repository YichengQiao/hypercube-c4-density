#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <vector>
using namespace std;
const array<pair<int,int>,7> cost{{{2,1},{3,2},{4,3},{3,3},{3,4},{2,3},{1,2}}};
int main(){
    for(int d=1;d<=3;d++){
        vector<pair<int,int>> edges;int ix[8][3]={};const int size=1<<d;
        for(int j=0;j<d;j++)for(int x=0;x<size;x++)if(!(x>>j&1)){ix[x][j]=edges.size();edges.emplace_back(x,x+(1<<j));}
        vector<int> face;for(int j=0;j<d;j++)for(int k=0;k<j;k++)for(int x=0;x<size;x++)if(!(x&(1<<j|1<<k)))
            face.push_back(1<<ix[x][j]|1<<ix[x][k]|1<<ix[x+(1<<k)][j]|1<<ix[x+(1<<j)][k]);
        vector<int> maxima;int n=1<<edges.size();
        auto legal=[&](int g){return none_of(face.begin(),face.end(),[&](int f){return (g&f)==f;});};
        for(int g=0;g<n;g++)if(legal(g)){
            bool max=true;for(int e=0;e<(int)edges.size();e++)if(!(g>>e&1)&&legal(g|(1<<e))){max=false;break;}if(max)maxima.push_back(g);
        }
        vector<int> induced(1<<size);
        for(int s=0;s<(1<<size);s++)for(int j=0;j<(int)edges.size();j++){auto [x,y]=edges[j];if((s>>x)&(s>>y)&1)induced[s]|=1<<j;}
        int boards;cin>>boards;while(boards--){int lower;cin>>lower;array<int,7> ans{};
            for(int s=0;s<(1<<size);s++){
                int horiz=0;for(auto u:maxima)horiz=max(horiz,popcount((unsigned)(u&~(lower&induced[s]))));
                int ver=popcount((unsigned)s);for(int i=0;i<7;i++)ans[i]=max(ans[i],cost[i].first*horiz+cost[i].second*ver);
            }
            cout<<d<<' '<<lower;for(auto t:ans)cout<<' '<<t;cout<<'\n';
        }
    }
}
