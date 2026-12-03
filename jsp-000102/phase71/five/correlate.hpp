#include <immintrin.h>
namespace cut {
#include "joined.cap"
}
using SS=array<int,16>;
int n6(Q v){return __builtin_popcountll(v);}
Q col[6]={};
void priceInit(){
 for(int i=0;i<6;i++)for(int x=0;x<64;x++)if(x>>i&1)col[i]|=1ull<<x;
 cut::open();
}
struct JoinTest {
 const H6 &g; int axis,need;M h[2];SS f[2],upper[2];
 JoinTest(const H6 &u,int k,int j,M hole):g(u),axis(k),need(j){
   for(int b=0;b<2;b++){
    Q mask=b?col[k]:~col[k];
    h[b]=_pext_u64(Q(hole)|(Q(~M(g[5]))<<32),mask);
    auto &cap=cut::table(h[b]);
    f[b][0]=0;
    for(int s=0;s<16;s++){
      if(s){
       int l=__builtin_ctz(s);f[b][s]=f[b][s^(1<<l)]+n6(g[l+(l>=axis)]&mask);
      }
      upper[b][s]=cap[16+s]-f[b][s];
    }
   }
 }
 bool allow(int b,SS &p,int joins){
   int total=joins+p[15]+f[b][15];
   if(total+32-N(h[b])<131)return true;
   S z;
   for(int l=0;l<4;l++)z[l]=p[1<<l]+f[b][1<<l];
   z[4]=joins;
   return cut::high_ok(h[b],z,total);
 }
 bool able(SS p[2]){
   int mx[2]={32,32};
   for(int b=0;b<2;b++)for(int s=0;s<16;s++)
     mx[b]=min(mx[b],upper[b][s]-p[b][s]);
   if(mx[0]+mx[1]<need)return false;
   for(int b=0;b<2;b++)while(mx[b]>=0&&!allow(b,p[b],mx[b]))--mx[b];
   return mx[0]+mx[1]>=need;
 }
};
bool checkAxis(H6 &b,H6 &c,int k,S &e,M h,int need){
  JoinTest p(b,k,40,h),q(c,k,need,h);
  SS f[2]={},r[2]={};
  for(int j=0;j<2;j++){
    int word=p.h[j]&65535;
    for(int s=1;s<16;s++){
      int t=N(s);
      for(M w:cut::face[s])if(w<65536)r[j][s]+=cut::price[t][_pext_u32(word,w)];
    }
  }
  auto go=[&](auto &go,int pos)->bool{
    if(pos==4)return p.able(f)&&q.able(f);
    int l=1<<pos,client=e[pos+(pos>=k)];
    for(int a=client-r[1][l];a<=r[0][l];a++){
      bool ok=true;
      for(int j=0;j<2;j++)for(int m=0;m<l;m++)
        if((f[j][m+l]=f[j][m]+(j?client-a:a))>r[j][m+l])ok=false;
      if(ok&&go(go,pos+1))return true;
    }
    return false;
  };
  return go(go,0);
}
bool check(H6 &b,H6 &c,S &e,M h,int need){
 for(int k=0;k<5;k++)if(!checkAxis(b,c,k,e,h,need))return false;
 return true;
}
