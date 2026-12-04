// Audit possible full-square subsets by direct physical boundary-word constraints.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
int split_depth=0;
int pc(int v){return popcount(unsigned(v));}
int lowq(int lo,int hi){int d=clamp(5,lo,hi);return (d-5)*(d-6)/2;}
struct Links{
    array<unsigned char,256> parent,sign{};
    Links(){for(int i=0;i<256;i++)parent[i]=i;}
    pair<int,int> find(int a){
        if(parent[a]==a)return {a,0};
        auto [p,z]=find(parent[a]);sign[a]^=z;parent[a]=p;return {p,sign[a]};
    }
    int value(int x,int j){
        auto [u,a]=find(x);auto [v,b]=find(x^(1<<j));
        return u==v?(a^b^(pc(x>>(j+1))%2)):-1;
    }
    int pin(int x,int j,int bit){
        auto [u,a]=find(x);auto [v,b]=find(x^(1<<j));
        int z=a^b^bit^(pc(x>>(j+1))%2);
        if(u==v)return z?-1:0;
        parent[v]=u;sign[v]=z;return 1;
    }
};

