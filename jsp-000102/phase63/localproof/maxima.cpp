#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using M = std::uint32_t;
int card(M w) { return std::popcount(w); }
M bit(int i) { return M{1} << i; }
struct Cube {
    int d, n;
    M all;
    std::vector<std::pair<int,int>> edges;
    std::vector<M> faces, maximal;
    std::vector<std::vector<M>> at;
    std::uint64_t leaves = 0;
    explicit Cube(int dim) : d(dim) {
        for (int x=0;x<1<<d;++x) for (int y=x+1;y<1<<d;++y)
            if (card(x^y)==1) edges.emplace_back(x,y);
        n=edges.size(); all=n==32? ~M{0} : bit(n)-1; at.resize(n);
        for (int v=0;v<1<<d;++v) for (int u=v+1;u<1<<d;++u) {
            if (card(v^u)!=2 || (v&u)!=v) continue;
            M f=0;
            for (int i=0;i<n;++i) {
                auto [x,y]=edges[i];
                if ((x&v)==v && (y&v)==v && (x&u)==x && (y&u)==y) f |= bit(i);
            }
            if (card(f)!=4) std::abort();
            faces.push_back(f);
            for (int i=0;i<n;++i) if (f&bit(i)) at[i].push_back(f);
        }
        grow(all,0,0);
        std::sort(maximal.begin(),maximal.end(),[](M a,M b){ return card(a)!=card(b)? card(a)>card(b) : a<b; });
    }
    void grow(M kept,M fixed,int first) {
        while (first<(int)faces.size() && (faces[first]&kept)!=faces[first]) ++first;
        if (first==(int)faces.size()) {
            ++leaves;
            for (M omit=all^kept;omit;omit&=omit-1) {
                M b=omit&-omit; bool indispensable=false;
                for (auto f:at[std::countr_zero(b)]) if ((f&~kept)==b) {indispensable=true;break;}
                if (!indispensable) return;
            }
            maximal.push_back(kept); return;
        }
        for (M u=faces[first]&~fixed;u;u&=u-1) {
            M b=u&-u; grow(kept^b,fixed,first+1); fixed|=b;
        }
    }
};
// A full square left in a proposed upper layer must lose one edge.
// Removing an edge destroys exactly the squares that contain it.
struct Upper {
    const Cube &c;
    M fullFaces;
    std::vector<M> incident;
    M table[4][256]{};
    std::vector<signed char> cache;
    explicit Upper(const Cube &cube): c(cube), fullFaces(bit(c.faces.size())-1),
        incident(c.n), cache(bit(c.faces.size()),-1) {
        cache[0]=0;
        for (int i=0;i<c.n;++i) for (unsigned j=0;j<c.faces.size();++j)
            if (c.faces[j]&bit(i)) incident[i]|=bit(j);
        for (int j=0;j<4;++j) for (M v=1;v<256;++v) {
            int i=8*j+std::countr_zero(v);
            table[j][v]=table[j][v&(v-1)]|(i<c.n?incident[i]:0);
        }
    }
    M unhit(M excluded) const {
        M hit=0;
        for (int j=0;j<4;++j) { hit |= table[j][excluded&255]; excluded >>=8; }
        return fullFaces^hit;
    }
    int tau(M squares) {
        if (cache[squares]>=0) return cache[squares];
        const M f=c.faces[std::countr_zero(squares)];
        int val=c.n;
        for(M u=f;u;u&=u-1)
            val=std::min(val,1+tau(squares & ~incident[std::countr_zero(u)]));
        return cache[squares]=val;
    }
    M optimalUpper(M excluded) {
        M s=unhit(excluded), removed=0;
        while (s) {
            M f=c.faces[std::countr_zero(s)];bool progressed=false;
            for(M u=f;u;u&=u-1) {
                unsigned k=std::countr_zero(u); M next=s & ~incident[k];
                if (tau(s)==1+tau(next)) { removed |= bit(k); s=next; progressed=true; break; }
            }
            if (!progressed) std::abort();
        }
        return c.all & ~(excluded|removed);
    }
    void check(M holes) {
        M active=0;
        for(int i=0;i<c.n;++i) {
            auto [x,y]=c.edges[i];
            if (!(holes&(bit(x)|bit(y)))) active|=bit(i);
        }
        int best=0; M winA=0,winB=0;
        const int maxA=card(c.maximal.front());
        for(M A:c.maximal) {
            if (card(A)+maxA<=best) break;
            M excluded=A&active;
            int potential=card(A)+c.n-card(excluded);
            if (potential<=best) continue;
            int val=potential-tau(unhit(excluded));
            if (val>best) { best=val;winA=A;winB=optimalUpper(excluded); }
        }
        if (best!=card(winA)+card(winB) || (winA&winB&active)) std::abort();
        std::cout<<holes<<" "<<best<<" "<<winA<<" "<<winB<<"\n";
    }
};
int main(int argc,char**argv) {
    if (argc!=2) return 2;
    int dim=std::stoi(argv[1]); if(dim!=3&&dim!=4) return 2;
    Cube c(dim);
    std::cerr<<"leaves "<<c.leaves<<" maximal "<<c.maximal.size()<<"\n";
    int hist[33]={};
    for(auto A:c.maximal) ++hist[card(A)];
    for (int i=0;i<33;++i) if(hist[i])std::cerr<<i<<" "<<hist[i]<<"\n";
    Upper U(c); M holes; while(std::cin>>holes) U.check(holes);
}

