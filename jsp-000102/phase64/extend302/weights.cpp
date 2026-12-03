#define main cell_main
#include "cells.cpp"
#undef main
int capflow(W g,int a,int b,int threshold){
    if(a>=b)return b*match(g,(threshold+b-1)/b);
    int L[8],R[8];fill(L,L+8,b);fill(R,R+8,b);int greed=0;
    for(W bits=g;bits;bits&=bits-1){int e=countr_zero(bits),x=e&7,y=x^((1<<(e>>3))&7);int f=min(a,min(L[x],R[y]));L[x]-=f;R[y]-=f;greed+=f;if(greed>=threshold)return greed;}
    int best=8*b;
    for(int subset=0;subset<256;subset++){
        int c=b*(8-popcount((unsigned)subset));if(c>=best)continue;int once=0,twice=0,thrice=0,four=0;
        for(int d=0;d<4;d++){int v=mv((g>>(8*d))&subset,d);four|=thrice&v;thrice|=twice&v;twice|=once&v;once|=v;}
        int terms[4]={once,twice,thrice,four};
        for(int i=0;i<4;i++)c+=(min((i+1)*a,b)-min(i*a,b))*popcount((unsigned)terms[i]);
        best=min(best,c);if(best==greed)break;
    }return best;
}
int main(){
    for(int d=0;d<4;d++)for(int j=0;j<d;j++)for(int x=0;x<16;x++)if(!(x&(1<<d|1<<j)))
        squares.push_back((1u<<edge(x,d))|(1u<<edge(x^(1<<j),d))|(1u<<edge(x,j))|(1u<<edge(x^(1<<d),j)));
    maximal(0,0);sort(large.begin(),large.end(),[](W x,W y){return popcount(x)>popcount(y);});
    if(large.size()!=140088)abort();
    int n;cin>>n;while(n--){
        W l;cin>>l;cout<<l;
        for(auto ab:{pair{2,1},pair{3,2},pair{4,3},pair{3,3},pair{3,4},pair{2,3},pair{1,2}}){
            auto [a,b]=ab;int best=0;for(W v:large){int cap=a*popcount(v)+16*b,dif=cap-best;if(dif<=0)break;
                best=max(best,cap-capflow(l&v,a,b,dif));}
            cout<<' '<<best;
        }cout<<'\n';
    }
}
