// Finish the sixth price window when exactly one coordinate has two inexpensive facets.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <immintrin.h>
#include <iostream>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;using W=uint32_t;constexpr U C=80000000000000ULL;
using Five=array<uint16_t,5>;
struct Graph{Five g;array<W,10> f;U fee;bool root;};
struct Item{uint16_t bridge;U price;};
struct Opt{W mask,bridge;U price;};
struct Patch{W area,base;};
int erase_bit(int x,int i){return (x% (1<<i))|((x>>(i+1))<<i);}
int insert_bit(int x,int i,int b){return (x%(1<<i))|((x>>i)<<(i+1))|(b<<i);}
int bit(const Five& g,int x,int j){return (g[j]>>erase_bit(x,j))&1;}
W face(const Five& g,int q){
    W f=0;int t=0;
    for(int j=0;j<5;++j)if(j!=q/2)for(int x=0;x<16;++x)if(!(x>>(j-(j>q/2))&1)){
        f|=W(bit(g,insert_bit(x,q/2,q%2),j))<<t++;
    }
    return f;
}
vector<Patch> patches(const Five& a,const Five& b){
    vector<Patch> result;
    for(int d=0;d<32;++d)if(popcount(unsigned(d))==3)for(int x=0;x<32;++x)if(!(d&x)){
        int jx[3],t=0;for(int j=0;j<5;++j)if(d>>j&1)jx[t++]=j;
        int vert[8];W mask=0;
        for(unsigned z=0;z<8;++z){vert[z]=x|_pdep_u32(z,d);mask|=W(1)<<vert[z];}
        W h=0;int k=0;
        for(int j=0;j<3;++j)for(int z=0;z<16;++z)if(!(z>>j&1)){
            h|=W(bit(z&8?b:a,vert[z&7],jx[j]))<<k++;
        }
        result.push_back({mask,h});
    }
    assert(result.size()==40);return result;
}
int main(){
    size_t n,small;int mult;cin>>n>>small>>mult;assert(mult==6 || mult==7);vector<Graph> all(n);
    using Outcomes=unordered_map<W,vector<Item>>;
    unordered_map<W,Outcomes> traces;
    vector<size_t> roots;
    for(size_t i=0;i<n;++i){
        int root;auto& g=all[i];cin>>root>>g.fee;
        for(auto& w:g.g)cin>>w;
        for(int q=0;q<10;++q)g.f[q]=face(g.g,q);
        traces[g.f[8]][g.f[9]].push_back({g.g[4],g.fee});
        if(root)roots.push_back(i);
    }
    unordered_map<W,U> four;for(size_t i=0;i<small;++i){W w;U fee;cin>>w>>fee;four[w]=fee;}
    assert(n==137008 && roots.size()==91 && small==217744);
    U pairs=0,domsorted=0,branches=0,tracks=0,legal=0,onepair=0,emitted=0;
    W plane[10]{};
    for(int x=0;x<32;++x)for(int j=0;j<5;++j)plane[2*j+((x>>j)&1)]|=W(1)<<x;
    for(auto z:roots){
        const auto& a=all[z];array<const Outcomes*,10> look;
        for(int q=0;q<10;++q)look[q]=&traces.at(a.f[q]);
        for(const auto& b:all){
            U ceiling=(mult-5)*C;
            if(b.fee<a.fee || a.fee+b.fee>ceiling)continue;
            ++pairs;
            array<vector<Opt>,5> lists;bool ok=true;U least=0;
            for(int j=0;j<5;++j){
                U lo=C+1;
                for(int q=2*j;q<=2*j+1;++q){
                    auto it=look[q]->find(b.f[q]);if(it==look[q]->end())continue;
                    for(auto& o:it->second)if(o.price+a.fee+b.fee<=ceiling){
                        lists[j].push_back({plane[q],_pdep_u32(o.bridge,plane[q]),o.price});lo=min(lo,o.price);
                    }
                }
                least+=lo;
                if(mult==6 && least+a.fee+b.fee>C){ok=false;break;}
            }
            if(!ok)continue;
            if(count_if(lists.begin(),lists.end(),[](auto& v){return !v.empty();})<11-mult)continue;
            ++domsorted;
            W common[5]{};
            for(int j=0;j<5;++j)common[j]=_pdep_u32(a.g[j]&b.g[j],plane[2*j]);
            set<W> seen;vector<Patch> fourfaces;
            auto test=[&](W m){
                if(!seen.insert(m).second)return;
                ++tracks;
                for(int j=0;j<5;++j)if(m&(m>>(1<<j))&common[j])return;
                ++legal;
                int singles=0;
                for(int j=0;j<5;++j){
                    int lows=0;
                    for(int q=2*j;q<=2*j+1;++q){
                        auto it=look[q]->find(b.f[q]);if(it==look[q]->end())continue;
                        auto bridge=_pext_u32(m,plane[q]);
                        lows+=any_of(it->second.begin(),it->second.end(),[&](auto& c){return c.bridge==bridge;});
                    }
                    if(lows>1)return;
                    singles+=lows;
                }
                if(singles<11-mult)return;
                ++onepair;
                if(fourfaces.empty())fourfaces=patches(a.g,b.g);
                U half=a.fee+b.fee;
                for(auto& p:fourfaces){
                    W f=p.base|(W(_pext_u32(m,p.area))<<24);auto it=four.find(f);
                    half+=(it==four.end()?C:it->second);
                    if(2*half>U(mult)*C)return;
                }
                ++emitted;cout<<"hit "<<2*half;
                for(int j=0;j<5;++j)cout<<" "<<(W(a.g[j])|(W(b.g[j])<<16));
                cout<<" "<<m<<"\n";
            };
            for(int omitted=-1;omitted<(mult==6?0:5);++omitted){
            vector<const vector<Opt>*> opts;
            for(int j=0;j<5;++j)if(j!=omitted)opts.push_back(&lists[j]);
            size_t d=opts.size();U limit=(mult-(10-d))*C;
            if(any_of(opts.begin(),opts.end(),[](auto v){return v->empty();}))continue;
            sort(opts.begin(),opts.end(),[](auto x,auto y){return x->size()<y->size();});
            U suffix[6]{};
            for(int j=int(d)-1;j>=0;--j){U mn=C;for(auto& o:*opts[j])mn=min(mn,o.price);suffix[j]=mn+suffix[j+1];}
            auto dfs=[&](auto&& self,size_t depth,W known,W m,U total)->void{
                if(total+suffix[depth]>limit)return;
                ++branches;
                if(depth==d){
                    W free=~known;assert(popcount(free)==(1<<(5-d)));
                    for(W q=free;;q=(q-1)&free){test(m|q);if(!q)break;}
                    return;
                }
                for(auto& o:*opts[depth])if(!((m^o.bridge)&known&o.mask))
                    self(self,depth+1,known|o.mask,m|o.bridge,total+o.price);
            };
            dfs(dfs,0,0,0,a.fee+b.fee);
            }
        }
    }
    cout<<"stats "<<pairs<<" "<<domsorted<<" "<<branches<<" "<<tracks<<" "<<legal<<" "<<onepair<<" "<<emitted<<"\n";
}
