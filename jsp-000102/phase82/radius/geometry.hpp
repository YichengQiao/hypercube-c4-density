// Exact gluing on a minimum-crossing axis when D=51 and the nearest distance is 19.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using V=vector<int>;
int other(int e){return e/8^(1<<(e%8));}
int encode(int v,int d){return 8*(v&~(1<<d))+d;}
int perimeter(const V&s){
    int m=7*s.size();
    for(int x:s)for(int y:s)m-=popcount(unsigned(x^y))==1;
    return m;
}
struct Label{V A;array<int,7> axes;};
Label label(const V &A){
    set<pair<int,int>> odd;
    for(int e:A)for(int i=0;i<7;i++)if(i!=e%8){
        int mask=(1<<i)|(1<<(e%8));pair<int,int> sq{e/8&~mask,mask};
        if(!odd.erase(sq))odd.insert(sq);
    }
    Label x{A,{}};for(auto[b,m]:odd)for(int i=0;i<7;i++)x.axes[i]+=m>>i&1;return x;
}
struct Map {array<int,7> p;int y;};
// For a seed root u, each group fixes the full inverse image u xor W of S.
map<V,vector<Map>> maps(const V&S){
    map<V,vector<Map>> out;array<int,7> p{0,1,2,3,4,5,6};
    do{
        for(int y:S){
            V W;for(int z:S){int x=0;for(int i=0;i<7;i++)if((y^z)>>p[i]&1)x|=1<<i;W.push_back(x);}
            sort(W.begin(),W.end());out[W].push_back({p,y});
        }
    }while(next_permutation(p.begin(),p.end()));
    return out;
}
