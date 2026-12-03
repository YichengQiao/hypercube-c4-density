/* Classify 302-edge light facets in the regular-tournament alternative.
   A real facet has two 132-edge layers perpendicular to the heavy axis. */
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#ifdef __BMI2__
#include <immintrin.h>
#endif
#include <iostream>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
using Word=uint32_t;using Wide=uint64_t;
using G=std::array<Word,6>;using Sig=std::array<unsigned char,6>;
struct Hash{size_t operator()(const G& g)const{size_t a=0;for(Word x:g)a=(a^(a>>17)^x)*1099511628211ull;return a;}};
Word masks[5];Wide half[6];
Word perm(Word w,int j){int shift=1<<j;Word lo=~masks[j]&masks[j+1];Word high=lo<<shift;
    return (w&~(lo|high))|((w&lo)<<shift)|((w&high)>>shift);}
G move(G g,int generator){
    if(generator==5){
        for(int k=1;k<6;k++)g[k]=((g[k]&masks[0])<<1)|((g[k]&~masks[0])>>1);
    }else{int j=generator;std::swap(g[j],g[j+1]);
        for(int k=0;k<6;k++)if(k!=j&&k!=j+1)g[k]=perm(g[k],j-(k<j));}
    return g;
}
struct Layer{G g;Sig dir{};unsigned char face[6][2][6]{};
    Layer(G h):g(h){for(int k=0;k<6;k++){
        dir[k]=std::popcount(g[k]);
        for(int j=0;j<6;j++)if(j!=k){
            int v=std::popcount(g[k]&masks[j-(k<j)]);face[j][0][k]=v;face[j][1][k]=dir[k]-v;
        }}}
};
int index(int x,int k){return (x&((1<<k)-1))|((x>>(k+1))<<k);}
Word compress32(Word src,Word mask){
#ifdef __BMI2__
    return _pext_u32(src,mask);
#else
    Word out=0;for(Word bit=1;mask;mask&=mask-1,bit<<=1)if(src&(mask&-mask))out|=bit;
    return out;
#endif
}
Wide expand64(Word src,Wide mask){
#ifdef __BMI2__
    return _pdep_u64(src,mask);
#else
    Wide out=0;for(;mask;mask&=mask-1,src>>=1)if(src&1)out|=mask&-mask;
    return out;
#endif
}
struct Candidate{Wide fixed,chosen;};
struct Search{
    const Layer &a,&b;const std::set<Sig>& spec;const std::vector<G>& catalogue;
    std::array<std::vector<Candidate>,3> options;
    int small[6][2]{},is42[6]{};Wide witness=0;Wide count=0;
    void finish(Wide domain,Wide selected){
        Wide free=~domain;if(std::popcount(free)!=8)std::abort();
        for(Wide extra=free;;extra=(extra-1)&free){
            Wide J=selected|extra;
            if(std::popcount(J)==38){
                bool ok=true;for(int k=0;k<6&&ok;k++){
                    int c=std::popcount(J&half[k]);
                    if(is42[k])ok=c==small[k][0]||c==small[k][0]+4;
                    else ok=c==small[k][0];
                    Wide left=expand64(a.g[k]&b.g[k],half[k]);
                    if(left&J&(J>>(1<<k)))ok=false;
                }
                if(ok){if(count==0)witness=J;count++;}
            }
            if(!extra)break;
        }
    }
    void combine(int i,Wide domain,Wide selected){
        if(i==3){finish(domain,selected);return;}
        for(auto opt:options[i])if(!((selected^opt.chosen)&domain&opt.fixed))
            combine(i+1,domain|opt.fixed,selected|opt.chosen);
    }
    bool test(bool& passed){
        int id=0;
        for(int j=0;j<6;j++){
            is42[j]=a.dir[j]+b.dir[j]==42;
            for(int s=0;s<2;s++){
                Sig row{};int l=0,total=0;
                for(int k=0;k<6;k++)if(k!=j){row[l]=a.face[j][s][k]+b.face[j][s][k];total+=row[l++];}
                small[j][s]=128-total;
                if(small[j][s]<0||small[j][s]>32)return false;
                if(!is42[j]||small[j][s]+4>32)continue;
                row[5]=small[j][s]+4;std::sort(row.begin(),row.end());if(!spec.contains(row))continue;
                G needle{};int p=0;
                for(int k=0;k<6;k++)if(k!=j){
                    Word side=masks[j-(k<j)];if(s)side=~side;
                    needle[p++]=compress32(a.g[k],side)|(compress32(b.g[k],side)<<16);
                }
                Wide face=s?~half[j]:half[j];
                for(auto it=std::lower_bound(catalogue.begin(),catalogue.end(),needle);
                    it!=catalogue.end()&&std::equal(needle.begin(),needle.begin()+5,it->begin());++it)
                    options[id].push_back({face,expand64((*it)[5],face)});
            }
            if(is42[j] && options[id++].empty())return false;
        }
        if(id!=3)std::abort();
        passed=true;combine(0,0,0);return count>0;
    }
};
int main(int argc,char**argv){
    int start=argc>1?std::atoi(argv[1]):0,stop=argc>2?std::atoi(argv[2]):122;
    for(int j=0;j<6;j++)for(int x=0;x<64;x++)if(!(x>>j&1)){half[j]|=Wide(1)<<x;if(j<5&&x<32)masks[j]|=Word(1)<<x;}
    std::vector<G> catalogue;catalogue.reserve(3375360);
    std::vector<Layer> roots;std::map<Sig,std::vector<G>> labels;std::set<Sig> spectra;
    G g;int size;while(std::cin>>size){for(Word &w:g)std::cin>>w;roots.emplace_back(g);
        Sig ss=roots.back().dir;std::sort(ss.begin(),ss.end());spectra.insert(ss);
        std::unordered_set<G,Hash> seen{g};std::vector<G> todo{g};
        for(size_t j=0;j<todo.size();j++)for(int k=0;k<6;k++){
            G h=move(todo[j],k);if(seen.insert(h).second)todo.push_back(h);
        }
        if(int(seen.size())!=size)std::abort();
        catalogue.insert(catalogue.end(),todo.begin(),todo.end());
        for(auto h:todo){Sig dir{};for(int k=0;k<6;k++)dir[k]=std::popcount(h[k]);labels[dir].push_back(h);}
    }
    std::sort(catalogue.begin(),catalogue.end());
    if(std::adjacent_find(catalogue.begin(),catalogue.end())!=catalogue.end()||catalogue.size()!=3375360)std::abort();
    auto t=clock();Wide pairs=0,marg=0,boards=0,words=0;
    for(int i=start;i<std::min(stop,int(roots.size()));i++){
        auto &a=roots[i];for(auto &[sig,pool]:labels){
            int n42=0,n46=0;for(int k=0;k<6;k++){n42+=a.dir[k]+sig[k]==42;n46+=a.dir[k]+sig[k]==46;}
            if(n42!=3||n46!=3)continue;
            for(auto &word:pool){Layer b(word);pairs++;Search s{a,b,spectra,catalogue};bool ok=false;
                if(s.test(ok)){if(s.count!=1)std::abort();{std::cout<<"W "<<i;for(Word v:b.g)std::cout<<" "<<v;
                    std::cout<<" "<<s.witness<<std::endl;}boards++;words+=s.count;}
                marg+=ok;
            }
        }
        if((i+1)%10==0)std::cerr<<i+1<<" "<<pairs<<" "<<marg<<" "<<boards<<" "<<double(clock()-t)/CLOCKS_PER_SEC<<std::endl;
    }
    std::cout<<"total "<<start<<" "<<stop<<" "<<pairs<<" "<<marg<<" "<<boards<<" "<<words<<std::endl;
}
