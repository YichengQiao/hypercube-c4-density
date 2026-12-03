/* Canonical six-cube labelling from a vertex and a sorted set of axis flags. */
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <vector>
using Word=std::uint32_t;
using Wide=std::uint64_t;
using Graph=std::array<Word,6>;
using Flag=std::array<unsigned,7>;
int indexOf(int x,int k){return (x&((1<<k)-1))|((x>>(k+1))<<k);}
bool on(const Graph& graph,int x,int k){return graph[k]>>indexOf(x,k)&1;}
struct Rename{
    std::array<int,6> axes;std::array<int,64> image;
};
struct Orbit{
    std::vector<Rename> perms;
    Orbit(){std::array<int,6> p{0,1,2,3,4,5};
        do {Rename t{};t.axes=p;
            for(int i=1;i<64;i++){
                int k=std::countr_zero(unsigned(i));
                t.image[i]=t.image[i&(i-1)]|1<<p[k];
            }
            perms.push_back(t);
        }while(std::next_permutation(p.begin(),p.end()));
    }
    std::pair<Graph,int> canonical(const Graph& g){
        int degree[64]{},dirs[6]{},facets[6][2]{};
        for(int k=0;k<6;k++)for(int x=0;x<64;x++)if(!(x>>k&1)&&on(g,x,k)){
            degree[x]++;degree[x^(1<<k)]++;dirs[k]++;
            for(int j=0;j<6;j++)if(j!=k)facets[j][x>>j&1]++;
        }
        Flag minKey;minKey.fill(std::numeric_limits<unsigned>::max());
        std::array<Flag,64> keys;
        unsigned axisFlag[64][6];
        for(int x=0;x<64;x++){
            Flag f;f[0]=degree[x];
            for(int k=0;k<6;k++){
                int n3=0,n0=0;
                for(int j=0;j<6;j++)if(j!=k){
                    int n=on(g,x,k)+on(g,x,j)+on(g,x^(1<<k),j)+on(g,x^(1<<j),k);
                    if(n==4)std::abort();n3+=n==3;n0+=n==0;
                }
                axisFlag[x][k]=((((dirs[k]*64+facets[k][x>>k&1])*8+degree[x^(1<<k)])*2+
                    on(g,x,k))*6+n3)*6+n0;
                f[k+1]=axisFlag[x][k];
            }
            std::sort(f.begin()+1,f.end());keys[x]=f;minKey=std::min(minKey,f);
        }
        Graph best;best.fill(~Word(0));int stabilize=0;
        for(int x=0;x<64;x++)if(keys[x]==minKey)
            for(const auto&t:perms){
                bool valid=true;for(int k=0;k<6;k++)if(axisFlag[x][k]!=minKey[1+t.axes[k]]){valid=false;break;}
                if(!valid)continue;
                Graph h{};
                for(int k=0;k<6;k++){
                    int nk=t.axes[k];
                    for(Word v=g[k];v;v&=v-1){
                        int a=std::countr_zero(v);
                        int y=(a&((1<<k)-1))|((a>>k)<<(k+1));
                        h[nk]|=Word(1)<<indexOf(t.image[y^x],nk);
                    }
                }
                if(h<best){best=h;stabilize=1;}else if(h==best)++stabilize;
            }
        if(!stabilize||46080%stabilize)std::abort();
        return {best,stabilize};
    }
};
int main(){
    Orbit cube;std::map<Graph,std::pair<int,int>> classes;Wide a0,a1,b0,b1;Word j;
    while(std::cin>>a0>>a1>>b0>>b1>>j){
        Graph g{};for(int k=0;k<4;k++)g[k]=((a0>>(16*k))&65535)|Word((b0>>(16*k))&65535)<<16;
        g[4]=a1|(b1<<16);g[5]=j;
        auto[h,s]=cube.canonical(g);auto& record=classes[h];
        if(record.first&&record.first!=s)std::abort();record.first=s;++record.second;
    }
    for(const auto& [g,n]:classes){for(Word w:g)std::cout<<w<<" ";std::cout<<46080/n.first<<" "<<n.second<<"\n";}
}
