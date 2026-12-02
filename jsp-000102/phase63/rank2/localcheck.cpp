// Reuse the independent Q3-to-Q5 census and the edge-pivot hitting-set search,
// generating the dense bottom list just once for the complete periodic ledger.
#define main singleMaskEntry
#include "../global/layers107.cpp"
#undef main
#include <ctime>
int main(){
    Cube q3(3),q4(4),q5(5);
    std::set<I> root3,label3,anchor4,r4,l4;
    for(I w=0;w<4096;w++)if(q3.free(w)){
        if(std::popcount(w)>=6)root3.insert(q3.rep(w));
        if(std::popcount(w)>=8)label3.insert(w);
    }
    lift(q3,q4,root3,label3,20,[&](W w){anchor4.insert(I(w));});
    for(I w:anchor4)r4.insert(q4.rep(w));
    for(I w:r4)if(std::popcount(w)>=22)for(int i=0;i<int(q4.morph.size());i++)l4.insert(q4.move(w,i));
    must(r4.size()==4651 && l4.size()==7752);
    std::array<std::vector<W>,3> bottom;
    lift(q4,q5,r4,l4,54,[&](W w){must(q5.free(w));int k=wt(w);must(54<=k&&k<=56);bottom[k-54].push_back(w);});
    must(bottom[0].size()==103483 && bottom[1].size()==1817 && bottom[2].size()==42);
    I mask;
    while(std::cin>>mask){
        auto start=std::clock();
        std::set<I> images;
        for(const auto&p:q5.morph){I im=0;for(I t=mask;t;t&=t-1)im|=I(1)<<p[std::countr_zero(t)];images.insert(im);}
        std::vector<W> active;
        for(I h:images){
            W m=0;
            for(int i=0;i<80;++i){auto[x,y]=q5.edge[i];if(!(h&(I(1)<<x|I(1)<<y)))m|=W(1)<<i;}
            active.push_back(m);
        }
        Detector check(q5);
        U pairs=0;
        for(int gi=0;gi<3;++gi)for(W bot:bottom[gi])for(W act:active){
            ++pairs;W blocked=bot&act;
            must(!check.possible(blocked,54+gi+80-wt(blocked)-107));
        }
        std::cout<<mask<<" "<<images.size()<<" "<<pairs;
        for(U n:check.stops)std::cout<<" "<<n;
        std::cout<<" "<<check.search<<" "<<double(std::clock()-start)/CLOCKS_PER_SEC<<std::endl;
    }
}

