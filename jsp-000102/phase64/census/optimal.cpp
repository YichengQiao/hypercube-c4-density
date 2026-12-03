#define Q8_OPTIMAL_TABLE
#include "conditioned.cpp"
#include <set>
using Sig=std::set<uint64_t>;
void signatures(Scorer& score,U L,unsigned h,int cap,Sig& out){
  for(U H:score.top[h]){
    int budget=std::popcount(H)+16-cap;
    if(budget<0)break;
    U graph=L&(H|(U(255^h)<<24));
    if(score.nu(graph,budget+1)>budget)continue;
    // A completion below H deletes one crossing vertex or a horizontal edge.
    // Branch only on a remaining conflict. Each branch spends exactly one.
    auto run=[&](auto&&self,U conflicts,U horiz,U keep,int remaining)->void{
      if(!conflicts){
        if(remaining!=0)std::abort();
        int code=std::popcount(horiz&255)|(std::popcount((horiz>>8)&255)<<5)|
          (std::popcount(horiz>>16)<<10)|(std::popcount(keep)<<15);
#ifdef Q8_SLOT_SIGNATURE
        out.insert((uint64_t(keep)<<24)|horiz);
#else
        out.insert(code);
#endif
        return;
      }
      if(remaining==0)return;
      int e=std::countr_zero(conflicts),k=e/8,b=e%8;
      int x=(b&((1<<k)-1))|((b>>k)<<(k+1)),y=x^(1<<k);
      for(int z:{x,y}){
        U star=0;for(int j=0;j<4;j++)star|=U(1)<<(8*j+((z&((1<<j)-1))|((z>>(j+1))<<j)));
        self(self,conflicts&~star,horiz,keep&~(1u<<z),remaining-1);
      }
      if(k<3)self(self,conflicts&~(U(1)<<e),horiz&~(U(1)<<e),keep,remaining-1);
    };
    run(run,graph,H,65535,budget);
  }
}
int main(){Scorer s;U w,h;int cap;
 while(std::cin>>w>>h>>cap){Sig out;signatures(s,w,h,cap,out);if(out.empty())std::abort();
 std::cout<<w<<" "<<h;for(auto v:out)std::cout<<" "<<v;std::cout<<"\n";}
}
