// Only supplementary replay. Odd/even now drop the most significant bit.
#include<bits/stdc++.h>
#include<cuda.h>
using namespace std;
using U=unsigned;using W=uint64_t;using G=array<U,6>;using S=array<int,6>;
void need(CUresult a){assert(a==CUDA_SUCCESS);}
S sorted(S a){sort(a.begin(),a.end());return a;}
S counts(G g){S s;for(int i=0;i<6;i++)s[i]=popcount(g[i]);return s;}
int seat(int x){return (x&31)+32*(popcount(U(x))%2);}
G unpack(G raw){
   G out{};
   for(int d=0;d<6;d++)for(U k=raw[d];k;k&=k-1){
       U y=countr_zero(k),x=y+((y>>d)<<d);
       if(popcount(x)&1)x^=1<<d;
       out[d]|=1u<<seat(x);
   }
   return out;
}
template<int d> U swapaxis(U w){
   if constexpr(d==5)return w;
   else{
      constexpr U a=1<<d,m=~0u/((1u<<a)+1);
      return ((w&m)<<a)|((w>>a)&m);
   }
}
G flip(G g,int x){
    for(int k=0;k<6;k++){
       int t=x^((popcount(U(x))%2)<<k);
       auto f=[&]<int d>(){if(t>>d&1)g[k]=swapaxis<d>(g[k]);};
       f.operator()<0>();f.operator()<1>();f.operator()<2>();
       f.operator()<3>();f.operator()<4>();
    }
    return g;
}
struct Result{int count;W free;};
Result compute(G x,G y,W ok=~0ull){
    U avail=ok, left=avail, right=ok>>32,links[32]={};int mate[32];
    for(int i=0;i<6;i++)for(U b=x[i]&y[i]&left;b;b&=b-1){
       int r=countr_zero(b);
       links[r]|=1u<<((r^(1<<i))&31);
    }
    U visited;
    auto path=[&](auto&self,int k)->bool{
       if(U v=links[k]&right){
          int i=31-countl_zero(v);right^=1u<<i;mate[i]=k;
          return true;
       }
       while(U v=links[k]&~visited){
          int i=31-countl_zero(v);
          visited|=1u<<i;
          if(self(self,mate[i])){mate[i]=k;return true;}
       }
       return false;
    };
    for(int j=31;j>=0;--j)if(left>>j&1){
       visited=~U(ok>>32);
       if(path(path,j))left^=1u<<j;
    }
    return {popcount(avail^left),W(left)|(W(right)<<32)};
}
using DB=map<S,vector<pair<G,int>>>;
vector<G>bank(DB&db,S goal,W mass,vector<unsigned char>&unique){
    vector<G>out;W total=0;
    S order{0,1,2,3,4,5}; // which source bit each output bit reads
    do{
        S key;for(int d=0;d<6;++d)key[order[d]]=goal[d];
        auto it=db.find(key);if(it==db.end())continue;
        U tag[32];
        for(U i=0;i<32;++i){
            U x=i+(popcount(i)%2)*32,y=0;
            for(int d=0;d<5;d++)if(x>>order[d]&1)y+=1u<<d;
            tag[i]=1u<<y;
        }
        for(auto[g,n]:it->second){
            total+=n;
            unique.push_back(n==46080);
            G a{};
            for(int d=0;d<6;d++)for(U k=g[order[d]];k;k&=k-1)a[d]|=tag[countr_zero(k)];
            out.push_back(a);
        }
    }while(next_permutation(order.begin(),order.end()));
    assert(total==720*mass&&!out.empty());return out;
}
