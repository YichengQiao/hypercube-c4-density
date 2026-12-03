// Independent 302 board census from Q6 facet relation (bottom Q5, top Q5) -> exact join sets.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
#ifdef __BMI2__
#include <immintrin.h>
#endif
using U=std::uint32_t;using L=std::uint64_t;using G=std::array<U,6>;
using Face=std::array<std::uint16_t,5>;using Sig=std::array<unsigned char,6>;
using V=std::array<L,7>;
struct Hash{size_t operator()(const Face& f)const{size_t h=0;for(auto v:f)h=(h^v)*0x9e3779b185ebca87ull;return h^(h>>31);}};
int ins(int x,int k){return ((x>>k)<<(k+1))|(x&((1<<k)-1));}
int rem(int x,int k){return ((x>>(k+1))<<k)|(x&((1<<k)-1));}
U compact(U x,U m){
#ifdef __BMI2__
return _pext_u32(x,m);
#else
U r=0;for(U b=1;m;m&=m-1,b<<=1)if(x&(m&-m))r|=b;return r;
#endif
}
L expand(U x,L m){
#ifdef __BMI2__
return _pdep_u64(x,m);
#else
L r=0;for(;m;m&=m-1,x>>=1)if(x&1)r|=m&-m;return r;
#endif
}
struct Root{G w;Sig ds;std::array<int,12> ptr;};
L half[6];U masks[5];std::vector<Root> roots;std::map<Sig,std::vector<std::pair<int,unsigned>>> candidates;
std::unordered_map<Face,int,Hash> lookup;std::vector<std::unordered_map<Face,std::vector<U>,Hash>> joins;
Sig sig(const G&g){Sig s;for(int k=0;k<6;k++)s[k]=std::popcount(g[k]);return s;}
Face face(const G&g,int j,int side){
    Face f{};int l=0;for(int k=0;k<6;k++)if(k!=j){
        U m=masks[j-(k<j)];f[l++]=compact(g[k],side?~m:m);
    }return f;
}
void root(G w){
    Root r{w,sig(w),{}};int rid=roots.size();
    for(int j=0;j<6;j++)for(int side=0;side<2;side++){
        auto f=face(w,j,side);auto [it,_]=lookup.emplace(f,lookup.size());r.ptr[2*j+side]=it->second;}
    for(unsigned t=0;t<64;t++)if(std::popcount(t)==3){
        Sig s{};for(int k=0;k<6;k++)s[k]=(t>>k&1?42:46)-r.ds[k];
        candidates[s].emplace_back(rid,t);}
    roots.push_back(r);
}
// The coordinate permutation lookup acts one bit-slice at a time, followed by an arbitrary translation.
struct Map6{
    using Tbl=std::array<std::array<U,256>,4>;std::vector<std::array<Tbl,6>> la;std::vector<std::array<int,6>> perm;
    Map6(){std::array<int,6> p{0,1,2,3,4,5};do{
        std::array<Tbl,6> t;int im[64]{};for(int x=1;x<64;x++)im[x]=im[x&(x-1)]|(1<<p[std::countr_zero((unsigned)x)]);
        for(int k=0;k<6;k++)for(int j=0;j<4;j++){t[k][j][0]=0;for(int s=1;s<256;s++){
            int x=ins(j*8+std::countr_zero((unsigned)s),k);
            t[k][j][s]=t[k][j][s&(s-1)]|(U(1)<<rem(im[x],p[k]));
        }}perm.push_back(p);la.push_back(t);
    }while(std::next_permutation(p.begin(),p.end()));}
    std::vector<G> images(const G&g){
        std::vector<G> v;v.reserve(46080);
        for(unsigned i=0;i<perm.size();i++){
            G h{};for(int k=0;k<6;k++){U w=g[k],y=0;for(int j=0;j<4;j++,w>>=8)y|=la[i][k][j][w&255];h[perm[i][k]]=y;}
            v.push_back(h);unsigned start=v.size()-1;
            for(int b=0;b<6;b++)for(int j=0;j<(1<<b);j++){
                G u=v[start+j];for(int k=0;k<6;k++)if(k!=b){int a=b-(k<b),t=1<<a;U m=masks[a];
                    u[k]=((u[k]&m)<<t)|((u[k]&~m)>>t);}
                v.push_back(u);
            }
        }
        std::sort(v.begin(),v.end());v.erase(std::unique(v.begin(),v.end()),v.end());return v;
    }
};
int total(const Face& f){int s=0;for(auto x:f)s+=std::popcount(x);return s;}
struct Option{L face,on;};
struct Walk{
    std::uint64_t pairs=0,boards=0,answers=0;
    void solve(const G& b){
        auto it=candidates.find(sig(b));if(it==candidates.end())return;
        // Only compute each physical top Q5 restriction once across all matching bottom roots.
        Face F[12];int card[12];
        for(int j=0;j<6;j++)for(int side=0;side<2;side++){int i=2*j+side;F[i]=face(b,j,side);card[i]=total(F[i]);}
        for(auto [ri,axes]:it->second){
            ++pairs;auto &r=roots[ri];std::array<std::vector<Option>,3> choices;int z=0;bool ok=true;
            for(unsigned s=axes;s;s&=s-1){int j=std::countr_zero(s);
                for(int e=0;e<2;e++){int i=2*j+e;auto& db=joins[r.ptr[i]];auto f=db.find(F[i]);if(f==db.end())continue;
                   L region=e?~half[j]:half[j];for(U p:f->second)choices[z].push_back({region,expand(p,region)});}
                if(choices[z++].empty()){ok=false;break;}
            }if(!ok)continue;
            // Testing that all non-dense faces could have 128 precedes counting the admitted boards.
            int v0[6];for(int j=0;j<6;j++){
                v0[j]=128-total(face(r.w,j,0))-card[2*j];
                int v1=128-total(face(r.w,j,1))-card[2*j+1];if(v0[j]<0||v0[j]>32||v1<0||v1>32)ok=false;
            }if(!ok)continue;++boards;
            for(auto a:choices[0])for(auto c:choices[1])for(auto e:choices[2]){
                if(((a.on^c.on)&a.face&c.face)||((a.on^e.on)&a.face&e.face)||((c.on^e.on)&c.face&e.face))continue;
                L free=~(a.face|c.face|e.face),taken=a.on|c.on|e.on;
                if(std::popcount(free)!=8)std::abort();
                for(L w=free;;w=(w-1)&free){
                    L J=taken|w;
                    if(std::popcount(J)==38){
                        bool good=true;
                        for(int j=0;j<6&&good;j++){
                            int d=std::popcount(J&half[j])-v0[j];
                            if(d!=0&&!(d==4&&(axes>>j&1)))good=false;
                            if((expand(r.w[j]&b[j],half[j])&J&(J>>(1<<j)))!=0)good=false;
                        }
                        if(good){++answers;for(int k=0;k<6;k++)std::cout<<(L(r.w[k])|(L(b[k])<<32))<<" ";std::cout<<J<<"\n";}
                    }if(!w)break;
                }
            }
        }
    }
};
int main(){
    for(int k=0;k<6;k++)for(int x=0;x<64;x++)if(!(x>>k&1)){half[k]|=L(1)<<x;if(k<5&&x<32)masks[k]|=U(1)<<x;}
    std::vector<int> sizes;int size;G g;while(std::cin>>size){for(auto&v:g)std::cin>>v;root(g);sizes.push_back(size);}
    joins.resize(lookup.size());Map6 map;std::vector<G> universe;
    for(unsigned i=0;i<roots.size();i++){
        auto images=map.images(roots[i].w);if(images.size()!=sizes[i])std::abort();
        for(auto &w:images){Face a,b;for(int k=0;k<5;k++){a[k]=w[k];b[k]=w[k]>>16;}
            auto p=lookup.find(a);if(p!=lookup.end())joins[p->second][b].push_back(w[5]);
            universe.push_back(w);}
    }
    Walk facet;for(const auto &w:universe)facet.solve(w);
    std::cerr<<universe.size()<<" "<<facet.pairs<<" "<<facet.boards<<" "<<facet.answers<<"\n";
}
