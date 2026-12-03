#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_set>
#include <vector>
using L=uint64_t;using G=std::array<L,7>;
struct H{size_t operator()(const G&g)const{size_t h=1125899906842597ull;for(L v:g)h=(h^(h>>31)^v)*0x9e3779b185ebca87ull;return h;}};
int inf(int x,int k){int m=(1<<k)-1;return (x&m)|((x&~m)<<1);}
int del(int x,int k){int m=(1<<k)-1;return (x&m)|((x>>(k+1))<<k);}
struct Gen{
    int pos[7];L table[7][8][256]{};
    explicit Gen(int s){
        for(int k=0;k<7;k++){
            pos[k]=s<5&&k==s?s+1:s<5&&k==s+1?s:k;
            for(int j=0;j<8;j++)for(int u=1;u<256;u++){
                int x=inf(8*j+std::countr_zero(unsigned(u)),k);int y=x;
                if(s==5)y^=1;else if(s==6)y^=64;else if(((x>>s)^(x>>(s+1)))&1)y^=3<<s;
                table[k][j][u]=table[k][j][u&(u-1)]|(L(1)<<del(y,pos[k]));
            }
        }
    }
    G operator()(const G&g)const{G out;for(int k=0;k<7;k++){L v=g[k],u=0;
        for(int j=0;j<8;j++,v>>=8)u|=table[k][j][v&255];out[pos[k]]=u;}return out;}
};
int main(){std::vector<Gen> group;for(int i=0;i<7;i++)group.emplace_back(i);
    int tag,id;G g;std::map<G,std::vector<std::pair<int,int>>> wanted;
    while(std::cin>>tag>>id){for(L &x:g)std::cin>>x;wanted[g].emplace_back(tag,id);}
    while(!wanted.empty()){
        G start=wanted.begin()->first;std::vector<G> q{start};std::unordered_set<G,H> visited{start};
        std::vector<int> primary,rooted;
        for(size_t i=0;i<q.size();i++){G w=q[i];
            auto it=wanted.find(w);if(it!=wanted.end()){
                for(auto [t,j]:it->second)(t==1?primary:rooted).push_back(j);wanted.erase(it);}
            for(auto &f:group){G u=f(w);if(visited.insert(u).second)q.push_back(u);}
        }
        if(primary.size()!=1)std::abort();std::sort(rooted.begin(),rooted.end());
        std::cout<<primary[0]<<" "<<q.size();for(int j:rooted)std::cout<<" "<<j;std::cout<<"\n";
    }
}
