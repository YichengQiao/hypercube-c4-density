// Independent physical audit of the three light-triple boards.
// Index the 28 incident edges by sorted physical addresses.
#include <iostream>
#include <set>
#include <map>
#include <bit>
#include <vector>
#include <array>
#include <algorithm>
#include <cassert>
using namespace std;
using U=unsigned;
int size(U m){return popcount(m);}
int edge(int x,int k){return 8*(x&~(1<<k))+k;}
int q(U m){int k=size(m)-5;return k*(k-1)/2;}
struct Face{U mask,par;};
struct Board{
 map<int,U> bits;
 array<U,4> stars{};
 vector<Face> F;
 vector<U> W;
 U all=0;
 Board(int u,int v){
  for(int x=0;x<4;x++)for(int k=0;k<8;k++)bits[edge(x,k)]=0;
  for(auto&[k,b]:bits){b=all+1;all|=b;}
  assert(size(all)==28);
  U S=bits[0]|bits[1]|bits[edge(u,2)]|bits[edge(v,3)];
  for(int x=0;x<4;x++)for(int k=0;k<8;k++){
   stars[x]|=bits[edge(x,k)];
   if(k>=5&&k!=(x?6:5))S|=bits[edge(x,k)];
  }
  W={S};
  for(U a:stars){auto save=W;for(U b:save)W.push_back(b^a);}
  map<int,int> repeat;
  for(int x=0;x<256;x++)for(int i=0;i<8;i++)for(int j=0;j<i;j++){
   if(x&((1<<i)|(1<<j)))continue;
   int A=edge(x,i),B=edge(x^(1<<j),i),C=edge(x,j),D=edge(x^(1<<i),j);
   U y=bits[A]|bits[B],z=bits[C]|bits[D];
   if(!(y|z))continue;
   assert(size(y|z)>=2);
   F.push_back({y|z,size(y)==2?y:z});
   for(int e:{A,B,C,D})if(!bits[e] && e%8>=5){
    assert(size(y|z)==2);assert(++repeat[e]==1);
   }
  }
  assert(F.size()==85);
 }
 bool accept(U w,U missing,int t){
  U source=all^missing^w,cover=source|w;
  int r=t+size(missing&w),n=680+2*r-size(w);
  if(r<5||n>682)return false;
  int H[2]={},upper=3+t*(3-t);
  for(int x=0;x<4;x++){H[size(x)%2]+=q(stars[x]&source);upper-=q(stars[x]&cover);}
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
  // Join independently computed roles at every gauge of size 12.
  for(U s:W)if(size(s)==12){
   map<U,vector<U>> index;
   for(U m=s;m;m=(m-1)&s){
    int r=t+size(m);
    if(r<5||r>7)continue;
    int possible=3+t*(3-t);
    for(auto f:F) if((m&f.mask)&&size((s^m)&f.mask)%2)possible++;
    if(possible>=1+3*r) index[m&seen].push_back(m);
   }
   vector<U> next;
   for(U a:candidates)for(U b:index[s&a]) next.push_back(a|b);
   seen|=s;candidates.swap(next);
  }
  for(U x=all^seen;x;x&=x-1){
   auto saved=candidates;
   for(U a:saved)candidates.push_back(a|(x&-x));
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
 for(pair<int,int> a:{pair{1,2},pair{1,3},pair{3,3}}){
  auto [u,v]=a;Board B(u,v);
  for(int t=0;t<=3;t++){
   cout<<u<<' '<<v<<' '<<t;
   auto result=B.solve(t);assert(!result.second);cout<<'\n';
  }
 }
}
