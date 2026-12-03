#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
using U=uint32_t;
using G=array<U,6>;
using W=uint64_t;
int main(){
 static_assert(endian::native==endian::little);
 array<U,8>r;map<array<int,4>,pair<int,W>> hist;
 U masks[6][6]{};
 for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(i!=j){
    for(int v=0;v<64;v++)if(!(v>>i&1)&&!(v>>j&1))
       masks[i][j]|=1u<<_pext_u32(v,63^(1<<i));
    assert(popcount(masks[i][j])==16);
 }
 while(cin.read(reinterpret_cast<char*>(r.data()),sizeof(r))){
    G blocked{};int evens=0,small=33,large=0,total=0,odd=0;
    for(int i=0;i<6;i++){
       int n=popcount(r[i]);total+=n;
       small=min(small,n);large=max(large,n);odd+=n%2;
       for(int j=0;j<i;j++){
          U x=masks[i][j],y=masks[j][i];
          U a=_pext_u32(r[i],x),b=_pext_u32(r[i],~x);
          U c=_pext_u32(r[j],y),d=_pext_u32(r[j],~y);
          assert(!(a&b&c&d));evens+=16-popcount(a^b^c^d);
          blocked[i]|=_pdep_u32(b&c&d,x)|_pdep_u32(a&c&d,~x);
          blocked[j]|=_pdep_u32(a&b&d,y)|_pdep_u32(a&b&c,~y);
       }
    }
    int add=192;
    for(int j=0;j<6;j++)add-=popcount(r[j]|blocked[j]);
    assert(total==130&&small>=18&&small<=21&&large<=26&&r[6]&&46080%r[6]==0&&r[7]);
    auto&v=hist[{small,odd,evens,add}];
    v.first++;v.second+=r[6];
 }
 assert(cin.eof()&&cin.gcount()==0);
 for(auto&[s,v]:hist){
    for(int i:s)cout<<i<<' ';
    cout<<v.first<<' '<<v.second<<'\n';
 }
}
