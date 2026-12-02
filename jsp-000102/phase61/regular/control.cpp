#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <random>
#include <vector>
using Mask=__uint128_t;
int pop(Mask x){return std::popcount((uint64_t)x)+std::popcount((uint64_t)(x>>64));}
struct Face{Mask mask;int dense;std::array<int,5> js;};
int main(){
    std::array<Mask,7> bit{}; std::vector<Face> fs;
    for(int x=0;x<128;++x) for(int i=0;i<7;++i) if((x>>i)&1)bit[i]|=Mask(1)<<x;
    int p=0;for(int i=0;i<7;++i)for(int j=i+1;j<7;++j,++p)
      for(int a=0;a<2;++a)for(int b=0;b<2;++b){
        Face f{(a?bit[i]:~bit[i])&(b?bit[j]:~bit[j]),a!=b && a==((17976>>p)&1),{}};
        for(int k=0,z=0;k<7;++k)if(k!=i&&k!=j)f.js[z++]=k;
        fs.push_back(f);
      }
    std::vector<int> ideals;for(int w=0;w<256;++w){
        bool ok=true;for(int v=0;v<8;++v) if(w>>v&1)for(int i=0;i<3;++i)
            if(v>>i&1 && !(w>>(v^(1<<i))&1))ok=false;
        if(ok)ideals.push_back(w);
    }
    std::array<std::vector<int>,256> moves; for(int w:ideals)for(int u:ideals)if(std::popcount((unsigned)(w^u))==1)moves[w].push_back(u);
    auto fast=[&](Mask w){
        int penalty=2*std::abs(pop(w)-40);
        for(int i=0;i<7;++i){
            int q=pop(w&bit[i]);int a=std::abs(q-15);
            if(i>=3)a=std::min({a,std::abs(q-20),std::abs(q-25)});
            penalty+=a;
        }
        return penalty;};
    auto score=[&](Mask w){
        int penalty=fast(w);
        for(Face f:fs){Mask v=w&f.mask;int n=pop(v);
            int req=128+f.dense;
            int outside=144-n;
            penalty+=std::max(req-outside,0);
            if(n>=9)continue; // 2^5 edge isoperimetry: internal<=cap(n), but no bound used for accepting below.
            int inner=0;for(int k:f.js)inner+=pop(v&(v>>(1<<k)));
            penalty+=std::max(req-(112+4*n-inner),0);
        }
        return penalty;};
    std::mt19937 r(6117); Mask saved=0;int best=200,steps=0;
    for(int restart=0;restart<32 && best; ++restart){
        Mask w=0;for(int k=0;k<16;++k)w|=(Mask)ideals[r()%ideals.size()]<<(8*k);
        int s=score(w);
        for(int it=0;it<16000 && best;++it,++steps){
            int j=r()%16;unsigned byte=(unsigned char)(w>>(8*j));
            Mask z=w^(Mask(byte^moves[byte][r()%moves[byte].size()])<<(8*j));
            int t=score(z);double temp=1.6*(16000-it)/16000.0+0.10;
            if(t<=s || double(r())/4294967296.0 < std::exp((s-t)/temp)) {s=t;w=z;}
            if(s<best){best=s;saved=w;}
        }
    }
    std::printf("best %d iterations %d mask %016llx%016llx\n",best,steps,(unsigned long long)(saved>>64),(unsigned long long)saved);
}

