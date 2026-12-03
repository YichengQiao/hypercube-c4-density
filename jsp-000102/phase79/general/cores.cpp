#include <iostream>
#include <array>
#include <vector>
#include <algorithm>
#include <bit>
using namespace std;
using U=unsigned;
int pc(U x){return popcount(x);}
constexpr U all=(1u<<28)-1;
U s[4]={3,5,10,12},sp[4],face[25],pa[25];
int q(int d){return (d-5)*(d-6)/2;}
int rays(U W,U M){
 int n=0;
 for(U S:sp)n+=pc(S&M)*pc(S&W&~M);
 return n;
}
vector<U> labels(U W,int t) {
 vector<U> out;
 for(U M=W;M;M=(M-1)&W){
  int r=pc(M)+t;
  if(r<5||r>7)continue;
  int n=rays(W,M)+3+t*(3-t);
  for(U f:face)n+=((f&M)!=0) && pc(f&W&~M)%2;
  if(n>=1+3*r)out.push_back(M);
 }
 return out;
}
bool test(U W, U G, int t){
 U H=W^G, R=W|G, M=W&~G;
 int r=pc(M)+t, size=683+2*r-3-pc(W);
 if(r<5||size>682)return false;
 int goal=1+3*r, budget=(2048-3*size)/2;
 int d[4];
 for(int i=0;i<4;i++){
  d[i]=q(pc(s[i]&H));goal+=q(pc(s[i]&R));
 }
 if(d[0]+d[3]>budget||d[1]+d[2]>budget)return false;
 int n=rays(W,M)+3+t*(3-t);
 for(int i=0;i<25;i++){
  U f=face[i];
  int p=1-(pc(f&H)%2);
  if(!i && p)return false;
  if(pc(G&f)+p==4)return false;
  int u=pc(R&f)+p;
  if(u==4)++n;
  if(u==2 && pc(pa[i]&R)!=1)--n;
 }
 return n>=goal;
}
int main() {
 for(int i=0;i<4;i++){sp[i]=63u<<(4+i*6);s[i]|=sp[i];}
 face[0]=15;pa[0]=9;
 for(int j=0;j<4;j++)for(int k=0;k<6;k++){
  int m=1+6*j+k;
  for(int i=0;i<4;i++)if(s[i]>>j&1)pa[m]|=1u<<(4+i*6+k);
  face[m]=pa[m]|(1<<j);
 }
 U B; int num=0;
 while(cin>>B){
  U W[16]={B};
  for(int i=1;i<16;i++)W[i]=W[i&(i-1)]^s[countr_zero((U)i)];
  // Complement gauge need not have size 12 when internal edges changed.
  // Cover spoke entries by the matching color gauges or enumerate remaining bits.
  int best=0;
  for(int i=1;i<16;i++)if(pc(W[i])==12 && pc(W[i]&B)<pc(W[best]&B))best=i;
  U Y=W[best], Z=all&~(B|Y);
  for(int t=0;t<=3;t++){
   int n=0;
   auto a=labels(B,t),b=labels(Y,t);
   for(U x:a)for(U y:b)if(!(B&Y&(x^y))){
    U z=Z;
    do{
     U G=all^(x|y|z);
     if(test(B,G,t) && test(Y,G,t) && all_of(W,W+16,[&](U V){return test(V,G,t);})){
       ++n;cout<<num<<" "<<t<<" "<<B<<" "<<G<<endl;
     }
     z=(z-1)&Z;
    }while(z!=Z);
   }
   cerr<<num<<" "<<pc(Z)<<" "<<t<<" "<<n<<endl;
  }
  ++num;
 }
}
