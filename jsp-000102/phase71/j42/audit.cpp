// Independent pass with both endpoints marked for every bond.
// Every rejection has an explicit greedy matching. No maximum matching needed.
#include <array>
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Mask=uint64_t;
using Quota=array<int,5>;
using Grid=array<Mask,5>;
Mask low[5];

struct View { int id, budget; Grid incidence; };

Grid decode(const array<int,10>& w){
    Grid g{};
    for(int h=0;h<2;h++)for(int d=0;d<5;d++){
        int i=0;
        for(int v=0;v<32;v++)if(!(v>>d&1)){
            if((w[5*h+d]>>i)&1)g[d]|=(Mask(1)<<(32*h+v)) | (Mask(1)<<(32*h+v+(1<<d)));
            i++;
        }
    }
    return g;
}

int cover(const Grid& g,int start,int step){
    Mask free=~Mask(0);
    for(int j=0,d=start;j<5;j++,d=(d+step)%5){
        const int gap=1<<d;
        Mask f=free & g[d];
        Mask flip=((f&low[d])<<gap)|((f&~low[d])>>gap);
        free^=f&flip;
    }
    return popcount(~free)/2;
}

int main(){
    for(int d=0;d<5;d++)for(int x=0;x<64;x++)if(!(x>>d&1))low[d]|=Mask(1)<<x;
    int left,right;cin>>left>>right;
    map<Quota,vector<View>> groups;
    for(int i=0;i<left;i++){
        Quota q;array<int,10>w;int edges=0;
        for(auto &n:q)cin>>n;
        for(auto &n:w){cin>>n;edges+=popcount(unsigned(n));}
        groups[q].push_back({i,edges-86,decode(w)});
    }
    long long count=0;
    for(int h=0;h<right;h++){
        array<int,10>a,c;
        for(auto &v:a)cin>>v;
        for(auto &v:c)cin>>v;
        Grid ga=decode(a),gc=decode(c);
        Quota order{0,1,2,3,4}; int t=0;
        do{
            Quota goal;
            for(int d=0;d<5;d++)goal[order[d]]=85-(popcount(ga[d])+popcount(gc[d]))/2;
            auto &group=groups[goal];
            for(int f=0;f<64 && !group.empty();f++){
                Grid shifted{};
                for(int y=0;y<64;y++){
                    int x=(y^f)&32;
                    for(int d=0;d<5;d++)x|=(((y^f)>>order[d])&1)<<d;
                    for(int d=0;d<5;d++)if(ga[d]>>x&1)shifted[order[d]]|=Mask(1)<<y;
                }
                for(auto &v:group){
                    count++;
                    Grid g;
                    for(int d=0;d<5;d++)g[d]=shifted[d]&v.incidence[d];
                    bool rejected=false;
                    for(int d=0;d<5&&!rejected;d++)
                        rejected=cover(g,d,1)>v.budget||cover(g,d,4)>v.budget;
                    if(!rejected)cout<<v.id<<" "<<h<<" "<<t*32+(f&31)<<" "<<(f>>5)<<" "<<v.budget<<"\n";
                }
            }
            t++;
        }while(next_permutation(order.begin(),order.end()));
    }
    cerr<<count<<"\n";
}
