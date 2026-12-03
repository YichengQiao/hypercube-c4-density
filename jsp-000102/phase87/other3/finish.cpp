#include <bits/stdc++.h>
using namespace std;
using W=uint64_t;
using V=array<W,7>;
using P=array<int,7>;
int shift(int d){return (1<<d)&63;}
W masks[7];
W flip(W u,int d){return ((u&masks[d])<<shift(d))|((u&~masks[d])>>shift(d));}
// Reindex on the even endpoint, by its six low bits.
V orient(V a,P p,int x){
 V b{};
 for(int d=0;d<7;d++)for(W t=a[d];t;t&=t-1){
   int y=countr_zero(t);y+=(y>>d)<<d;
   int z=x;for(int i=0;i<7;i++)z^=((y>>i)&1)<<p[i];
   if(popcount((unsigned)z)%2)z^=1<<p[d];
   b[p[d]]|=1ull<<(z&63);
 }
 return b;
}
bool greedy(V const&q,int a,int k){
 W l=0,r=0;
 for(int j=0;j<7;j++,a=(a+k)%7){
   W w=q[a]&~l&~flip(r,a);
   l|=w;r|=flip(w,a);
 }
 return popcount(l)>=44;
}
int exact(V const&q){
 W adj[64]={},vis;
 int p[64];fill(p,p+64,-1);
 for(int d=0;d<7;d++)for(W w=q[d];w;w&=w-1){
    int a=countr_zero(w);adj[a]|=1ull<<(a^shift(d));
 }
 auto dfs=[&](auto &self,int b)->bool{
    for(W t;(t=adj[b]&~vis);){
       int j=countr_zero(t);vis|=1ull<<j;
       if(p[j]<0||self(self,p[j])){p[j]=b;return true;}
    }return false;
 };
 int m=0;
 for(int a=0;a<64;a++){vis=0;if(dfs(dfs,a)&&++m>=44)break;}
 return m;
}
int main(){
 for(int d=0;d<7;d++)for(int a=0;a<64;a++)if(!(a>>d&1))masks[d]|=1ull<<a;
 P id{0,1,2,3,4,5,6};int n,f;cin>>n>>f;
 vector<V>near(n);
 for(auto&v:near){for(W&x:v)cin>>x;v=orient(v,{1,2,3,4,5,0,6},0);}
 long count=0,slow=0,fail=0;
 for(int d=0;d<f;d++){
   V F;for(auto&w:F)cin>>w;
   for(int t=0;t<4;t++){
     P p=id;if(t&1)swap(p[1],p[2]);if(t&2)swap(p[4],p[5]);
     for(int x=0;x<128;x++){
       V b=orient(F,p,x);
       for(auto&a:near){
         count++;V c;for(int i=0;i<7;i++)c[i]=b[i]&a[i];
         if(greedy(c,0,1)||greedy(c,6,6)||greedy(c,2,3)||greedy(c,5,2))continue;
         slow++;
         if(exact(c)<44)fail++;
       }
     }
   }
 }
 assert(cin);cout<<count<<" "<<slow<<" "<<fail<<endl;
}
