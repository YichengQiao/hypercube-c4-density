// Alternate whole-vertex view. Every undirected edge is stored twice.
#include <iostream>
#include <charconv>
#include <cstdint>
#include <bit>
#include <string>
#include <cassert>
#include <immintrin.h>
using namespace std;
using W=__uint128_t;using U=uint64_t;
W low[7];
W flip(W v,int i){return ((v&low[i])<<(1<<i))|((v&~low[i])>>(1<<i));}
W expand(U q,int i){
   W p=i==6 ? W(q) : W(_pdep_u64(q,U(low[i]))) | (W(_pdep_u64(q>>32,U(low[i])))<<64);
   return p|flip(p,i);
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    for(int i=0;i<7;i++)for(int v=0;v<128;v++)if(!(v>>i&1))low[i]|=W(1)<<v;
    string line;long count[4]{};
    while(getline(cin,line)){
      const char*p=line.data(),*end=p+line.size();
      U t[19];
      for(auto&x:t){
        auto r=from_chars(p,end,x);assert(r.ec==errc());p=r.ptr;
        if(p!=end){assert(*p==' ');p++;}
      }
      assert(p==end&&popcount(t[0])==13&&t[18]==37);
      W g[7];g[6]=expand(~t[0],6);U total=0;
      for(int i=0;i<6;i++){
        U z=t[1+i]|(t[7+i]<<32);
        g[i]=expand(z,i);assert(popcount(z)==t[13+i]);total+=popcount(z);
      }
      assert(total==247);
      int k=0;
      for(int i=0;i<7;i++){
        W blockers=0;
        for(int j=0;j<7;j++)if(j!=i)blockers|=flip(g[i],j)&g[j]&flip(g[j],i);
        assert(!(blockers&g[i]));
        if(~(blockers|g[i])&&i!=5)k|=i==6?2:1;
      }
      ++count[k];if(!k)cout<<line<<"\n";
    }
    for(int i=0;i<4;i++)cerr<<count[i]<<" ";
}
