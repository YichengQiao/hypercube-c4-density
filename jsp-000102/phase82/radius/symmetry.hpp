// Enumerate seven-switch sets of weight 31 up to translations and permutations of Q8.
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
using Shape=vector<int>;
using Shapes=set<Shape>;
array<vector<int>,2048> neighbors,squares;
vector<int> all_edges;
int edge(int x,int i){return 8*(x&~(1<<i))+i;}
int endv(int e){return (e/8)^(1<<(e%8));}
int weight(const Shape &s){
    array<int,49> a{};int t=0;
    for(int e:s)for(int f:squares[e])a[t++]=f;
    sort(a.begin(),a.begin()+t);int result=0;
    for(int i=0,j;i<t;i=j){j=i+1;while(j<t&&a[j]==a[i])j++;result+=(j-i)%2;}
    return result;
}
void geometry(){
    for(int x=0;x<256;x++)for(int i=0;i<8;i++)if(!(x>>i&1)){
        int e=edge(x,i);all_edges.push_back(e);
        for(int j=0;j<8;j++)if(i!=j){
            neighbors[e].push_back(edge(x,j));neighbors[e].push_back(edge(x^(1<<i),j));
            neighbors[e].push_back(edge(x^(1<<j),i));
            squares[e].push_back(256*(8*min(i,j)+max(i,j))+(x&~(1<<j)));
        }
    }
}

Shape canonical(const Shape &s){
    int degree[256]={};vector<int> points;
    for(int e:s)for(int x:{e/8,endv(e)})if(!degree[x]++)points.push_back(x);
    vector<int> low,origins;
    for(int o:points){
        vector<int> k;
        for(int x:points)k.push_back(16*popcount(unsigned(o^x))+degree[x]);
        sort(k.begin(),k.end());
        if(origins.empty()||k<low){low=k;origins.clear();}
        if(k==low)origins.push_back(o);
    }
    Shape best;
    for(int o:origins){
        vector<pair<vector<int>,int>> keys;
        for(int i=0;i<8;i++){
            vector<int> k;
            for(int x:points)if((o^x)>>i&1)k.push_back(16*popcount(unsigned(o^x))+degree[x]);
            if(k.empty())continue;
            sort(k.begin(),k.end());
            int along=0;for(int e:s)along+=(e%8==i);
            k.insert(k.begin(),along);keys.emplace_back(k,i);
        }
        sort(keys.begin(),keys.end());
        vector<int> order;
        vector<pair<int,int>> groups;
        for(int i=0,j;i<int(keys.size());i=j){
            j=i+1;while(j<int(keys.size())&&keys[i].first==keys[j].first)j++;
            groups.emplace_back(i,j);
            for(int z=i;z<j;z++)order.push_back(keys[z].second);
        }
        auto explore=[&](auto&& self,int j)->void{
            if(j<int(groups.size())){
                auto [a,b]=groups[j];
                do{self(self,j+1);}while(next_permutation(order.begin()+a,order.begin()+b));
                return;
            }
            int reverse[8]={},mapv[256]={};
            for(int h=0;h<int(order.size());h++)reverse[order[h]]=h;
            for(int x:points)for(int h=0;h<int(order.size());h++)mapv[x]|=(((x^o)>>order[h])&1)<<h;
            Shape out;
            for(int e:s)out.push_back(edge(mapv[e/8],reverse[e%8]));
            sort(out.begin(),out.end());
            if(best.empty()||out<best)best=out;
        };
        explore(explore,0);
    }
    assert(!best.empty());return best;
}

