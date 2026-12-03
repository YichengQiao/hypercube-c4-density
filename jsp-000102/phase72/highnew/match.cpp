#include<bits/stdc++.h>
using namespace std;using U=uint32_t;using G=array<U,6>;
int a[6][32];
G pack(G g){G z={};for(int i=0;i<6;i++)for(U t=g[i];t;t&=t-1)z[i]|=1u<<(a[i][countr_zero(t)]>>1);return z;}
template<int i>U sw(U v){if constexpr(!i)return v;else {constexpr U s=1u<<(i-1),L=~0u/((1u<<s)+1);return ((v&L)<<s)|((v>>s)&L);}}
template<int i> void one(G g,U&x,U&y){U h=g[i]&~x&~sw<i>(y);x|=h;y|=sw<i>(h);}
int matching(G f,G g,int limit){
 for(int i=0;i<6;i++)g[i]&=f[i];
 U x=0,y=0;
 #define M(d) one<d>(g,x,y)
 M(0);M(1);M(2);M(3);M(4);M(5);
 if(popcount(x)>limit)return limit+1;
 x=y=0;M(5);M(4);M(3);M(2);M(1);M(0);
 if(popcount(x)>limit)return limit+1;
 #undef M
 U m[32]={};for(int d=0;d<6;d++)for(U t=g[d];t;t&=t-1){int i=countr_zero(t);m[i]|=1u<<(i^((1<<d)>>1));}
 int z=0,r[32];fill_n(r,32,-1);U seen;
 auto go=[&](auto&self,int i)->bool{
  while(m[i]&~seen){int j=countr_zero(m[i]&~seen);seen|=1u<<j;
  if(r[j]<0||self(self,r[j])){r[j]=i;return true;}}
  return false;
 };
 for(int i=0;i<32;++i){seen=0;if(go(go,i)&&++z>limit)return z;}
 return z;
}
#ifndef HELPER_ONLY
int main(){
 for(int i=0;i<6;i++){
   int k=0;for(int x=0;x<64;x++)if(!(x>>i&1))a[i][k++]=(popcount((unsigned)x)%2)?x^(1<<i):x;
 }
 G q={};for(U&v:q)cin>>v;
 vector<G>far;G g;
 while(cin>>g[0]){for(int j=1;j<6;j++)cin>>g[j];far.push_back(pack(g));}
 int p[6]={0,1,2,3,4,5},hist[33]={},lo=32;do{for(int t=0;t<64;t++){
    int im[64];im[0]=t;for(int x=1;x<64;x++)im[x]=im[x&(x-1)]^(1<<p[countr_zero((U)x)]);
    G near={};
    for(int i=0;i<6;++i)for(U m=q[i];m;m&=m-1){
       int x=im[a[i][countr_zero(m)]];if(popcount((U)t)%2)x^=1<<p[i];
       near[p[i]]|=1u<<(x>>1);
    }
    for(auto&f:far){int m=matching(f,near,20);lo=min(lo,m);hist[m]++;}
 }}while(next_permutation(p,p+6));for(int i=0;i<33;i++)if(hist[i])cout<<i<<" "<<hist[i]<<endl;
}
#endif
