// Labelled six-cubes are stored as 64 adjacency lists of six binary flags.
// Test actual isomorphisms to each queried graph. No canonical mask is used.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using Cube = array<int,64>;
using Bits = uint64_t;
using Label = pair<int,int>;
struct Mark { Cube near,far; Bits vertical; Label label; };
struct Invariants { array<int,7> degrees{}; array<int,6> sizes{}; auto operator<=>(const Invariants&) const=default; };
Invariants invariant(const Cube& g){
    Invariants u;
    for(int a:g){
        ++u.degrees[popcount(unsigned(a))];
        for(int j=0;j<6;++j)u.sizes[j]+=(a>>j)&1;
    }
    sort(u.sizes.begin(),u.sizes.end());return u;
}
struct Perm { array<int,64> m{}; };
vector<Perm> perms;
template<typename Callback> bool isos(const Cube& src,const Cube& target,Callback record){
    // Pointing at a vertex with the rarest degree reduces the translations.
    auto h=invariant(src);int x=0;
    for(int a=1;a<64;++a)
        if(h.degrees[popcount(unsigned(src[a]))]<h.degrees[popcount(unsigned(src[x]))])x=a;
    for(const auto& p:perms){
        int origin_image=p.m[src[x]];
        for(int b=0;b<64;++b)if(target[b]==origin_image){
            int shift=p.m[x]^b;bool ok=true;
            for(int j=0;j<64 && ok;++j)ok=p.m[src[j]]==target[p.m[j]^shift];
            if(ok && record(p,shift))return true;
        }
    }
    return false;
}
using Extension = tuple<Cube,Bits,Label>;
int main(){
    array<int,6> axes={0,1,2,3,4,5};
    do{Perm p;for(int x=1;x<64;++x)p.m[x]=p.m[x&(x-1)]|(1<<axes[countr_zero(unsigned(x))]);
       perms.push_back(p);}while(next_permutation(axes.begin(),axes.end()));
    int n,active;cin>>n>>active;
    vector<Mark> all;
    for(int row=0;row<n;++row){
        array<int,128> g;for(auto& a:g)cin>>a;
        for(int j=0;j<7;++j)for(int b=0;b<2;++b){
            Mark a{};a.label={row,2*j+b};
            int lo=(1<<j)-1;
            auto erase=[&](int x){return (x&lo)|((x>>(j+1))<<j);};
            for(int x=0;x<64;++x){
                int v=(x&lo)|((x>>j)<<(j+1))|(b<<j);
                a.near[x]=erase(g[v]);a.far[x]=erase(g[v^(1<<j)]);
                if((g[v]>>j)&1)a.vertical|=Bits(1)<<x;
            }
            all.push_back(a);
        }
    }
    map<Invariants,vector<int>> candidates,representatives;
    map<Cube,int> known;
    int classes=0;
    for(int i=0;i<int(all.size());++i){
        const Cube& g=all[i].near;auto h=invariant(g);candidates[h].push_back(i);
        if(!known.count(g)){
            int c=-1;
            for(int j:representatives[h])
                if(isos(g,all[j].near,[](const Perm&,int){return true;})){c=known.at(all[j].near);break;}
            if(c<0){c=classes++;representatives[h].push_back(i);}
            known[g]=c;
        }
        cout<<known.at(g)<<" ";if(i%14==13)cout<<"\n";
    }
    map<Cube,set<Extension>> cache;
    auto extensions=[&](const Cube& base)->const set<Extension>&{
        if(cache.count(base))return cache.at(base);
        auto& out=cache[base];
        for(int k:candidates[invariant(base)]){
            const Mark& m=all[k];
            isos(m.near,base,[&](const Perm& p,int shift){
                Cube far{};Bits vertical=0;
                for(int x=0;x<64;++x){
                    int y=p.m[x]^shift;far[y]=p.m[m.far[x]];
                    if((m.vertical>>x)&1)vertical|=Bits(1)<<y;
                }
                out.emplace(far,vertical,m.label);return false;
            });
        }
        return out;
    };
    using Triple=pair<Label,Label>;
    set<Triple> triples;
    array<Cube,2> winner_far{};
    array<Bits,2> winner_vertical{};
    bool found=false;
    for(int j=0;j<7;++j){
        const auto& a=all[14*active+2*j];const auto& b=all[14*active+2*j+1];
        const auto& left=extensions(a.near);const auto& right=extensions(b.near);
        int agree=0,legal=0;
        for(const auto& [u,vu,l]:left)for(const auto& [v,vv,r]:right){
            triples.emplace(l,r);
            if(j==0 && l==Label{active,13} && r==Label{active,13} && !found){
                winner_far={u,v};winner_vertical={vu,vv};found=true;
            }
            for(const auto& [far,vertical,id]:extensions(u))if(far==v){
                ++agree;
                bool has_square=false;
                for(int x=0;x<64;++x)has_square|=bool(((a.vertical>>x)&1)&&((vu>>x)&1)&&((vv>>x)&1)&&((vertical>>x)&1));
                legal+=!has_square;
            }
        }
        cout<<"axis "<<j<<" "<<left.size()<<" "<<right.size()<<" "<<agree<<" "<<legal<<" "<<triples.size()<<"\n";
    }
    cout<<"classes "<<classes<<"\n";
    assert(found);
    for(int side=0;side<2;++side){
        cout<<"placement "<<winner_vertical[side];
        for(int x:winner_far[side])cout<<" "<<x;
        cout<<"\n";
    }
}
