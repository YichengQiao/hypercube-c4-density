/* Test local five-cube extensions of dense five-cube layers.
   A candidate second layer may delete any allowed edges. */
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using W=unsigned __int128;
using U=std::uint64_t;
W one(int i){return W(1)<<i;}
int pop(W a){return std::popcount(U(a))+std::popcount(U(a>>64));}
int first(W a){return U(a)?std::countr_zero(U(a)):64+std::countr_zero(U(a>>64));}
struct Geometry {
    W all=one(80)-1;
    std::vector<std::pair<int,int>> es;
    std::array<W,80> f{},at{};
    std::array<std::array<W,256>,10> tab{};
    Geometry(){
        for(int b:{0,16}) for(int k=0;k<4;k++)for(int x=0;x<16;x++)if(!(x&(1<<k)))es.emplace_back(x+b,(x+b)^(1<<k));
        for(int x=0;x<16;x++)es.emplace_back(x,x+16);
        int j=0;
        for(int k=0;k<5;k++)for(int l=0;l<k;l++)for(int x=0;x<32;x++) {
            int mask=(1<<k)|(1<<l); if(x&mask)continue;
            for(int i=0;i<80;i++) {
                auto [v,w]=es[i];
                if((v&~mask)==x && (w&~mask)==x) {f[j]|=one(i);at[i]|=one(j);}
            }
            if(pop(f[j])!=4)std::abort();
            ++j;
        }
        for(int j=0;j<10;j++)for(int m=1;m<256;m++)
            tab[j][m]=tab[j][m&(m-1)]|at[8*j+std::countr_zero(unsigned(m))];
    }
    W full(W omit) const {
        W touched=0;
        for(int j=0;j<10;j++,omit>>=8)touched|=tab[j][unsigned(omit)&255];
        return all^touched;
    }
    bool deletions(W squares,int budget,W &out) const {
        if(!squares){out=0;return true;}
        if(budget<=0||pop(squares)>4*budget)return false;
        W todo=squares;
        int lb=0,j=first(todo);
        while(todo) {
            if(++lb>budget)return false;
            W choices=f[first(todo)];
            while(choices) {int e=first(choices);choices&=choices-1;todo&=~at[e];}
        }
        for(W choices=f[j];choices;choices&=choices-1){
            int e=first(choices);
            if(deletions(squares&~at[e],budget-1,out)){out|=one(e);return true;}
        }
        return false;
    }
};
int main(){
    Geometry g;
    int target,n,lim;std::cin>>target>>n>>lim;
    std::vector<unsigned> masks(n);std::vector<W>active(n);
    for(int j=0;j<n;j++) {
        std::cin>>masks[j]; for(int i=0;i<80;i++){auto [x,y]=g.es[i];if(!((masks[j]>>x|masks[j]>>y)&1))active[j]|=one(i);}
    }
    unsigned a,b,c;U cnt=0,tested=0,viable=0;
    while(std::cin>>a>>b>>c) {
        W A=W(a)|(W(b)<<32)|(W(c)<<64);int k=pop(A);
        if(k<54 || k>56 || g.full(g.all^A))std::abort();
        if(++cnt>U(lim)&&lim>0)break;
        for(int j=0;j<n;j++){
            ++tested;
            W omit=A&active[j];int budget=k+80-pop(omit)-target;
            if(budget<0)continue;
            ++viable;W remove=0;
            if(g.deletions(g.full(omit),budget,remove)){
                W B=g.all&~(omit|remove);
                if(pop(A)+pop(B)<target || g.full(g.all^B) || (A&B&active[j]))std::abort();
                std::cout<<"YES "<<masks[j]<<" "<<a<<" "<<b<<" "<<c<<" "<<unsigned(B)<<" "<<unsigned(B>>32)<<" "<<unsigned(B>>64)<<" "<<cnt<<" "<<tested<<" "<<viable<<"\n";return 0;
            }
        }
    }
    std::cout<<"NONE "<<cnt<<" "<<tested<<" "<<viable<<"\n";
}
