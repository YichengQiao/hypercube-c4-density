#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
int main(){
 int e;long long checked=0;int cases=0;while(cin>>e){
  vector<int> T{e},points;for(int j=1;j<17;j++){cin>>e;T.push_back(e);}
  int deg[256]{},hits[256]{};for(int t:T){int x=t/8,b=1<<(t%8);assert(!(x&b));for(int u:{x,x^b}){deg[u]++;hits[u]|=b;}}
  for(int i=0;i<256;i++)if(deg[i])points.push_back(i);
  array<int,5> side{};
  auto exhaust=[&](auto&&next,int pos,int k,int len)->void{
   assert(len>=17);checked++;if(k==5)return;
   for(int j=pos;j<int(points.size());j++){
    int x=points[j],change=8-2*deg[x];
    for(int p=0;p<k;p++){unsigned d=x^side[p];if(has_single_bit(d))change+=(hits[x]&d)?2:-2;}
    side[k]=x;next(next,j+1,k+1,len+change);
   }};
  exhaust(exhaust,0,0,17);cases++;
 }
 cout<<cases<<" "<<checked<<"\n";
}

