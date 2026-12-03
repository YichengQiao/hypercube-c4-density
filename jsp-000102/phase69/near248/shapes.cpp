// Quotient a complete set of physical edge words by the actual H/column stabilizer.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint64_t;using Word=std::array<U,6>;
int main(){
    int id,number;U H;std::array<int,6> target;
    while(std::cin>>id>>H>>number){
        for(int& e:target)std::cin>>e;
        std::map<Word,int> ids;std::vector<Word> graphs(number);
        for(int i=0;i<number;++i){for(U& a:graphs[i])std::cin>>a;if(!ids.emplace(graphs[i],i).second)return 1;}
        int ord[128][7]={};std::vector<std::pair<int,int>> edges;
        for(int x=0;x<64;++x)for(int d=0;d<6;++d)if(!(x&(1<<d)))for(int z:{0,64}){
            ord[z+x][d]=edges.size();edges.emplace_back(z+x,d);}
        std::array<int,6> p{0,1,2,3,4,5};std::vector<std::array<int,384>> actions;
        do{
            bool perm=true;for(int j=0;j<6;++j)perm&=target[j]==target[p[j]];if(!perm)continue;
            int xs[64];for(int x=0;x<64;++x){int y=0;for(int d=0;d<6;++d)y|=((x>>d)&1)<<p[d];xs[x]=y;}
            for(int t=0;t<64;++t){
                bool keep=true;
                for(U bs=H;bs;bs&=bs-1)if(!((H>>(xs[std::countr_zero(bs)]^t))&1)){keep=false;break;}
                if(!keep)continue;
                for(int sw:{0,64}){
                    std::array<int,384> act{};int q=0;
                    for(auto [x,d]:edges){
                        int b=(xs[x&63]^t)|((x&64)^sw);act[q++]=ord[b&~(1<<p[d])][p[d]];
                    }
                    actions.push_back(act);
                }
            }
        }while(std::next_permutation(p.begin(),p.end()));
        std::set<int> used;std::cout<<"B "<<id<<" "<<actions.size()<<"\n";
        for(int i=0;i<number;++i){
            if(used.count(i))continue;std::set<int> pop;
            for(auto& act:actions){
                Word z{};for(int k=0;k<6;++k)for(U s=graphs[i][k];s;s&=s-1){
                    int to=act[64*k+std::countr_zero(s)];z[to/64]|=U(1)<<(to%64);}
                auto e=ids.find(z);if(e==ids.end())return 2;pop.insert(e->second);
            }
            for(int g:pop)if(!used.insert(g).second)return 3;
            std::cout<<"R "<<id<<" "<<i<<" "<<pop.size()<<"\n";
        }
        if(used.size()!=graphs.size())return 4;
    }
}

