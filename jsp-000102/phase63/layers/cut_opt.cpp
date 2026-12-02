#include "matching.hpp"
int main(){
 int lo,hi;std::cin>>lo>>hi;std::vector<Bank> g(lo+hi);for(auto& w:g)for(auto& c:w)std::cin>>c;
 int best=65,li=-1,ui=-1,tr=-1;std::array<int,7> p={0,1,2,3,4,5,6},arg{};
 long long terms=0;int permutations=0;
 do{
    if(p[6]!=6||p[0]<3||p[1]<3||p[2]<3)continue;
    permutations++;std::array<int,64> lab{};
    for(int v=0;v<64;v++){int x=v|(std::popcount((unsigned)v)%2<<6);
      for(int d=0;d<7;d++)if(x>>d&1)lab[v]|=(1<<p[d])&63;}
    for(int j=lo;j<lo+hi;j++){
      Bank w{},other;
      for(int d=0;d<7;d++)for(U c=g[j][d];c;c&=c-1)w[p[d]]|=U(1)<<lab[std::countr_zero(c)];
      for(int d=0;d<7;d++)other[d]=movebit(w[d],d);
      for(int z=0;z<64;z++){
        if(z){int k=std::countr_zero((unsigned)z);for(auto b:{&w,&other})for(U& c:*b)c=movebit(c,k);}
        int gray=z^(z>>1);
        for(int r=0;r<2;r++)for(int i=0;i<lo;i++){
          int nu=matching(g[i],r?other:w,best);terms++;
          if(nu<best){best=nu;li=i;ui=j-lo;tr=gray|((r^(std::popcount((unsigned)gray)&1))<<6);arg=p;}
        }
      }
    }
 }while(std::next_permutation(p.begin(),p.end()));
 std::cout<<best<<' '<<li<<' '<<ui<<' '<<tr<<' '<<terms<<' '<<permutations;
 for(int v:arg)std::cout<<' '<<v;std::cout<<'\n';
}
