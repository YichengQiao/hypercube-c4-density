#include <array>
#include <bit>
#include <iostream>
#include <algorithm>
#include <cassert>
using namespace std;
using Layer=array<unsigned,128>;
int pc(int n){return popcount(unsigned(n));}
Layer read(int n){
 Layer x{};
 for(int k=0;k<n;++k){int a,b;cin>>a>>b;
   assert(a>=0&&b>=0&&a<128&&b<128&&pc(a^b)==1);
   x[a]|=a^b;x[b]|=a^b;}
 return x;
}
int main(){
 Layer near=read(297);
 int best=0,hist[129]={};
 for(int k=0;k<77;k++){
  Layer s=read(301);
  for(int j=0;j<4;j++){
   auto mv=[&](int x){
     if(j%2&&pc(x&12)==1)x^=12;
     if((j/2)&&pc(x&48)==1)x^=48;
     return x;};
   for(int t=0;t<128;t++){
    Layer a;
    for(int x=0;x<128;x++)a[x]=near[x]&mv(s[mv(x^t)]);
    int m[128],reached[128]={};fill(m,m+128,-1);
    auto dfs=[&](auto& rec,int x,int id)->bool{
       if(reached[x]==id)return false;
       reached[x]=id;
       for(unsigned y=a[x];y;y&=y-1){
          int u=x^(y&-y);reached[u]=id;
          if(m[u]<0||rec(rec,m[u],id)){m[x]=u;m[u]=x;return true;}
       }
       return false;
    };
    int q=128;
    for(int x=0;x<128;x++)if(!(pc(x)%2))q-=dfs(dfs,x,x+1);
    hist[q]++;
    if(q<=best)continue;
    best=q;
    for(int x=0;x<128;x++)if(!(pc(x)%2)&&m[x]<0){bool b=dfs(dfs,x,129);assert(!b);}
    cout<<k<<" "<<j<<" "<<t<<" "<<q;
    for(int x=0;x<128;x++)if((pc(x)%2)^(reached[x]==129))cout<<" "<<x;
    cout<<endl;
   }
  }
 }
 for(int z:hist)cerr<<z<<" ";
}
