#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <map>
#include <vector>
using Mask=uint64_t;
using Word=std::array<Mask,6>;
using Ext=std::pair<Mask,Word>;
int main(){
    int d,num;std::cin>>d>>num;int N=1<<d;
    assert(d==5||d==6);
    std::vector<Word> words(num);
    std::vector<std::vector<Ext>> seeds(num);
    std::vector<std::set<Ext>> output(num);
    std::map<Word,int> table;
    for(int w=0;w<num;++w){
        for(int i=0;i<d;++i)std::cin>>words[w][i];
        assert(table.emplace(words[w],w).second);
        int no;std::cin>>no;
        while(no--){
            Ext e{};std::cin>>e.first;
            for(int i=0;i<d;++i)std::cin>>e.second[i];
            seeds[w].push_back(e);
        }
    }
    Word lo{};
    for(int i=0;i<d;++i)for(int v=0;v<N;++v)
        if(!(v>>i&1))lo[i]|=Mask(1)<<v;
    std::array<int,6> perm{0,1,2,3,4,5};
    uint64_t matches=0;
    do{
        std::array<int,64> dest{};
        for(int x=1;x<N;++x)dest[x]=dest[x&(x-1)]|(1<<perm[std::countr_zero(unsigned(x))]);
        auto move=[&](Mask w,int t){
            Mask image=0;
            while(w){
                image|=Mask(1)<<(dest[std::countr_zero(w)]^t);
                w&=w-1;
            }
            return image;
        };
        for(int r=0;r<num;++r){
            Word z{};
            for(int i=0;i<d;++i)z[perm[i]]=move(words[r][i],0);
            for(int g=0;g<N;++g){
                if(g){
                    int b=std::countr_zero(unsigned(g)),q=1<<b;
                    for(int j=0;j<d;++j)z[j]=((z[j]&lo[b])<<q)|((z[j]>>q)&lo[b]);
                }
                auto it=table.find(z);if(it==table.end())continue;
                ++matches;int t=g^(g>>1);
                for(auto& e:seeds[r]){
                    Word top{};
                    for(int i=0;i<d;++i)top[perm[i]]=move(e.second[i],t);
                    output[it->second].emplace(move(e.first,t),top);
                }
            }
        }
    }while(std::next_permutation(perm.begin(),perm.begin()+d));
    std::cout<<matches<<'\n';
    for(int w=0;w<num;++w)for(auto& [v,t]:output[w]){
        std::cout<<w<<' '<<v;
        for(int i=0;i<d;++i)std::cout<<' '<<t[i];
        std::cout<<'\n';
    }
}
