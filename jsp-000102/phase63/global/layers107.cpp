// Independent Q3 -> Q4 -> Q5 catalogue and a packing/cover proof at one crossing mask.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using I=std::uint32_t;
using W=unsigned __int128;
using U=std::uint64_t;
int wt(W w){return std::popcount(U(w))+std::popcount(U(w>>64));}
int bit(W w){return U(w)?std::countr_zero(U(w)):64+std::countr_zero(U(w>>64));}
void must(bool b){if(!b)std::abort();}
struct Cube {
    int n,V,E; std::vector<std::pair<int,int>> edge; int slot[32][5]{}; std::vector<W> faces;
    std::vector<W> through; std::vector<std::vector<int>> morph; std::vector<std::array<std::array<I,256>,4>> image;
    Cube(int d):n(d),V(1<<d),E((1<<d)*d/2){
        for(int i=0;i<n;i++)for(int x=0;x<V;x++)if(!(x>>i&1)){
            slot[x][i]=slot[x^(1<<i)][i]=edge.size();edge.emplace_back(x,x^(1<<i));}
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int x=0;x<V;x++)if((x&(1<<i|1<<j))==0){
            W F=0;for(int e:{slot[x][i],slot[x][j],slot[x^(1<<i)][j],slot[x^(1<<j)][i]})F|=W(1)<<e;
            faces.push_back(F);}
        through.resize(E);
        for(int f=0;f<int(faces.size());++f)for(W p=faces[f];p;p&=p-1)through[bit(p)]|=W(1)<<f;
        std::array<int,5> axes{0,1,2,3,4};
        do{for(int b=0;b<V;b++){
            std::vector<int> px(V);for(int x=0;x<V;x++){
                int y=b;for(int i=0;i<n;i++)if(x>>i&1)y^=1<<axes[i];px[x]=y;}
            morph.push_back(px);
            if(n<5){
                std::array<std::array<I,256>,4> t{};
                for(int k=0;k<(E+7)/8;k++)for(int s=1;s<256;s++){
                    int e=k*8+std::countr_zero(unsigned(s));t[k][s]=t[k][s&(s-1)];
                    if(e<E){auto [x,y]=edge[e];int i=std::countr_zero(unsigned(px[x]^px[y]));
                        t[k][s]|=I(1)<<slot[px[x]][i];}}
                image.push_back(t);}
        }}while(std::next_permutation(axes.begin(),axes.begin()+n));
    }
    I move(I w,int j)const {auto&t=image[j];return t[0][w&255]|t[1][(w>>8)&255]|t[2][(w>>16)&255]|t[3][w>>24];}
    I rep(I w)const{I r=w;for(int j=0;j<int(image.size());j++)r=std::min(r,move(w,j));return r;}
    bool free(W w)const{for(W f:faces)if((f&w)==f)return false;return true;}
};
template<class F>void lift(const Cube& old,const Cube& next,const std::set<I>& roots,const std::set<I>& right,int min,F emit){
    struct Layer {I w;int k;std::array<int,5> count{};W l=0,r=0;};
    auto setup=[&](I w){Layer a{w,std::popcount(w)};for(I p=w;p;p&=p-1){
        auto [x,y]=old.edge[std::countr_zero(p)];int i=std::countr_zero(unsigned(x^y));++a.count[i];
        a.l|=W(1)<<next.slot[x][i];a.r|=W(1)<<next.slot[x|old.V][i];}return a;};
    std::vector<Layer>A,B;for(I w:roots)A.push_back(setup(w));for(I w:right)B.push_back(setup(w));
    for(const auto&a:A)for(const auto&b:B){
        int lo=min-a.k-b.k,hi=old.V;if(a.k>b.k)continue;
        for(int i=0;i<old.n;i++)hi=std::min(hi,a.count[i]+b.count[i]);
        if(lo>hi)continue;
        std::array<I,16> adj{};
        for(I common=a.w&b.w;common;common&=common-1){
            auto [x,y]=old.edge[std::countr_zero(common)];adj[x]|=I(1)<<y;adj[y]|=I(1)<<x;}
        auto choose=[&](auto&& self,I rem,int size,W incl)->void {
            if(size>=lo)emit(a.l|b.r|incl);
            if(size==hi)return;
            while(rem&&size+std::popcount(rem)>=lo){
                int x=std::countr_zero(rem);rem&=rem-1;
                self(self,rem&~adj[x],size+1,incl|(W(1)<<next.slot[x][old.n]));}
        };
        choose(choose,(I(1)<<old.V)-1,0,0);
    }
}
struct Detector{
    const Cube& G;std::array<std::array<W,256>,10> hit{};std::vector<W> damage;
    std::array<U,4> stops{};U search=0;W answer=0;
    Detector(const Cube& q):G(q),damage(q.faces.size()){
        for(int j=0;j<10;j++)for(int s=1;s<256;s++)hit[j][s]=hit[j][s&(s-1)]|q.through[j*8+std::countr_zero(unsigned(s))];
        for(int j=0;j<int(q.faces.size());j++)for(W p=q.faces[j];p;p&=p-1)damage[j]|=q.through[bit(p)];
    }
    W squares(W missing)const{W touched=0;
        for(int j=0;j<10;++j,missing>>=8)touched|=hit[j][unsigned(missing)&255];
        return ((W(1)<<80)-1)^touched;}
    // Each line's disjoint squares need distinct missing top edges. For any remainder,
    // branch on inclusion/exclusion of the available edge meeting the most unhit faces.
    bool cover(W rem,W available,int t){
        ++search;if(!rem){answer=0;return true;}if(t<=0||wt(rem)>4*t)return false;
        W work=rem;for(int k=0;work;k++){if(k==t)return false;work&=~damage[bit(work)];}
        int best=-1,deg=0;
        for(W p=available;p;p&=p-1){int e=bit(p),v=wt(G.through[e]&rem);if(v>deg){best=e;deg=v;}}
        if(!deg||wt(rem)>t*deg)return false;
        W rest=available&~(W(1)<<best);
        if(cover(rem&~G.through[best],rest,t-1)){answer|=W(1)<<best;return true;}
        return cover(rem,rest,t);
    }
    bool possible(W forced,int t){
        if(t<0){++stops[0];return false;}
        W rem=squares(forced);if(wt(rem)>4*t){++stops[1];return false;}
        W work=rem;for(int k=0;work;k++){if(k==t){++stops[2];return false;}work&=~damage[bit(work)];}
        ++stops[3];return cover(rem,~forced&((W(1)<<80)-1),t);
    }
};
int main(int argc,char**argv){
    I mask=argc>1?std::stoul(argv[1]):18575904;int target=argc>2?std::stoi(argv[2]):107;
    Cube q3(3),q4(4),q5(5);std::set<I> root3,label3,r4,l4;
    for(I w=0;w<4096;w++)if(q3.free(w)){
        if(std::popcount(w)>=6)root3.insert(q3.rep(w));if(std::popcount(w)>=8)label3.insert(w);}
    std::set<I> anchor4;lift(q3,q4,root3,label3,20,[&](W w){anchor4.insert(I(w));});
    for(I w:anchor4)r4.insert(q4.rep(w));
    for(I w:r4)if(std::popcount(w)>=22)for(int i=0;i<int(q4.morph.size());i++)l4.insert(q4.move(w,i));
    must(r4.size()==4651&&l4.size()==7752);
    std::set<I> images;for(const auto& p:q5.morph){
        I v=0;for(I w=mask;w;w&=w-1)v|=I(1)<<p[std::countr_zero(w)];images.insert(v);}
    std::vector<W> tight;
    for(I h:images){W active=0;for(int i=0;i<80;i++){auto [x,y]=q5.edge[i];
        if(!((h>>x|h>>y)&1))active|=W(1)<<i;}tight.push_back(active);}
    Detector D(q5);std::array<U,81> counts{};bool found=false;U tested=0;
    lift(q4,q5,r4,l4,54,[&](W w){
        if(found)return;
        int k=wt(w);must(q5.free(w));++counts[k];
        unsigned holeIndex=0;for(W tightEdge:tight){
            ++tested;W blocked=w&tightEdge;int limit=k+80-wt(blocked)-target;
            if(D.possible(blocked,limit)){found=true;W top=((W(1)<<80)-1)&~(blocked|D.answer);
                must(q5.free(top)&&wt(w)+wt(top)>=target&&!(w&top&tightEdge));
                auto it=images.begin();std::advance(it,holeIndex);
                std::cout<<"witness "<<*it<<" "<<U(w)<<" "<<U(w>>64)<<" "<<U(top)<<" "<<U(top>>64)<<"\n";break;}++holeIndex;}
    });
    std::cout<<r4.size()<<" "<<l4.size()<<" "<<images.size()<<" "<<counts[54]<<" "<<counts[55]<<" "<<counts[56]<<" "<<tested;
    for(U v:D.stops)std::cout<<" "<<v;std::cout<<" "<<D.search<<" "<<found<<"\n";
    if(!found){must(counts[54]==103483&&counts[55]==1817&&counts[56]==42);must(tested==105342*images.size());}
}
