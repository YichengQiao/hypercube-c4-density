// Physical audit of the 14-exit case.
// Index the 35 incident edges by sorted physical addresses.
#include <iostream>
#include <set>
#include <map>
#include <bit>
#include <vector>
#include <array>
#include <algorithm>
#include <cassert>
using namespace std;
using U=unsigned long long;
int size(U m){return popcount(m);}
int edge(int x,int k){return 8*(x&~(1<<k))+k;}
int q(U m){int k=size(m)-5;return k*(k-1)/2;}
struct Face{U mask,par;};
struct Board{
 map<int,U> bits;
 array<U,5> stars{};
 vector<Face> F;
 vector<U> W;
 U all=0;
 Board(int u){
  for(int x=0;x<5;x++)for(int k=0;k<8;k++)bits[edge(x,k)]=0;
  for(auto&[k,b]:bits){b=all+1;all|=b;}
  assert(size(all)==35);
  U S=0;
  for(int x=0;x<5;x++)for(int k=0;k<8;k++){
   stars[x]|=bits[edge(x,k)];
   if(k>=5&&(x!=u || k!=5))S|=bits[edge(x,k)];
  }
  W={S};
  for(U a:stars){auto save=W;for(U b:save)W.push_back(b^a);}
  for(int x=0;x<256;x++)for(int i=0;i<8;i++)for(int j=0;j<i;j++){
   if(x&((1<<i)|(1<<j)))continue;
   int A=edge(x,i),B=edge(x^(1<<j),i),C=edge(x,j),D=edge(x^(1<<i),j);
   U y=bits[A]|bits[B],z=bits[C]|bits[D];
   if(!(y|z))continue;
   assert(size(y|z)>=2);
   F.push_back({y|z,size(y)==2?y:z});
   for(int e:{A,B,C,D})if(!bits[e] && e%8>=5){
    assert(size(y|z)==2);
   }
  }
  
 }
 bool accept(U w,U missing,int t){
  U source=all^missing^w,cover=source|w;
  int r=t+size(missing&w),n=682+2*r-size(w);
  if(r<5||n>682)return false;
  int H[2]={},upper=1;
  for(int x=0;x<5;x++){H[size(x)%2]+=q(stars[x]&source);upper-=q(stars[x]&cover);}
  if(2*max(H[0],H[1])>2048-3*n)return false;
  for(auto f:F){
   U m=f.mask;
   if(size(m)==2){
    upper+=((w&m)==m&&size(missing&m)==1);
    continue;
   }
   int out=1-size(source&m)%2;
   if(size(m)==4&&out)return false;
   if(size(m&~missing)+out==4)return false;
   int l=size(cover&m)+out;
   upper+=(l==4)-(l==2&&size(cover&f.par)!=1);
  }
  return upper>=1+3*r;
 }
 pair<int,int> solve(int t){
  vector<U> candidates={0};
  U seen=0;

  while(seen!=all){
   vector<U> next;
   U V=W[0];int score=10000;
   for(U w:W)if(w&~seen){
    int z=5*size(w)+size(w&~seen);
    if(z<score){score=z;V=w;}
   }
   vector<U> fs,exact,done;
   for(U s:stars)if((s&~(seen|V))==0)done.push_back(s);
   for(auto f:F){
    if(size(f.mask&V)>1)fs.push_back(f.mask&V);
    if(size(f.mask)==4 && !(f.mask&~(seen|V)))exact.push_back(f.mask);
   }
   for(U a:candidates){
    U B=V&~seen;
    for(U y=B;;y=(y-1)&B){
      U missing=y|a,m=missing&V;
      int r=t+size(m);
      bool ok=true;
      for(U s:exact)if(size((missing^V)&s)%2==0)ok=false;
      if(ok && r>=5 && 2*r<=size(V)){
        int possible=1;
        for(U f:fs)possible+=bool(f&m)&&size(f&(V^m))%2;
        for(U s:done)possible-=q(s&(V|~missing));
        if(possible>=1+3*r)next.push_back(missing);
      }
      if(!y)break;
    }
   }
   seen|=V;candidates.swap(next);
   assert(candidates.size()<20000000);
  }
  int base=0,valid=0;
  for(U x:candidates){
   if(!accept(W[0],x,t))continue;
   base++;
   if(all_of(W.begin(),W.end(),[&](U w){return accept(w,x,t);}))valid++;
  }
  cout<<' '<<candidates.size()<<' '<<base<<' '<<valid;
  return {base,valid};
 }
};
int main(){
 for(int u:{0,1,3}){
  Board B(u);
  for(int t=0;t<=1;t++){
   cout<<u<<' '<<t;
   auto result=B.solve(t);assert(!result.second);cout<<endl;
  }
 }
}
