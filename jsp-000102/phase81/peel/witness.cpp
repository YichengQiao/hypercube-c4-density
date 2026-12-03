// Verify that every transferred word admits a length-15 alternative
// revealing an edit of loss 0, 1 or 2. No dependency on geometry.hpp.
#include <algorithm>
#include <array>
#include <iostream>
#include <cassert>
#include <vector>
using namespace std;
int addr(int x,int i){return 8*min(x,x^(1<<i))+i;}
int main(){
  array<int,15>w;
  while(cin>>w[0]){
    for(int i=1;i<15;i++)cin>>w[i];
    bool S[2048]={};int inc[2048]={};
    vector<int>sites;
    for(int e:w){
      assert(0<=e&&e<2048&&addr(e/8,e%8)==e&&!S[e]);
      S[e]=1;sites.push_back(e/8);sites.push_back(e/8+(1<<(e%8)));
    }
    sort(sites.begin(),sites.end());
    sites.erase(unique(sites.begin(),sites.end()),sites.end());
    int D=0;
    for(int i=0;i<8;i++)for(int j=0;j<i;j++)for(int x=0;x<256;x++)if(!(x>>i&1)&&!(x>>j&1)){
      int a=addr(x,i),b=addr(x,j),c=addr(x+(1<<i),j),d=addr(x+(1<<j),i);
      if(S[a]^S[b]^S[c]^S[d])D++,inc[a]++,inc[b]++,inc[c]++,inc[d]++;
    }
    assert(D==53);
    for(int e:w)assert(inc[e]<=4);
    int count=15,low=0;
    auto flip=[&](int x){
      for(int i=0;i<8;i++){
        int e=addr(x,i),v=1-2*S[e];
        S[e]^=1;count+=v;
        if(inc[e]>=5)low+=v;
      }
    };
    vector<int> path;
    auto search=[&](auto&&self,int from,int n)->bool{
      if(!n)return count==15&&low>0;
      for(int k=from;k+n<=int(sites.size());k++){
        int x=sites[k];flip(x);path.push_back(x);
        if(self(self,k+1,n-1))return true;
        path.pop_back();flip(x);
      }
      return false;
    };
    for(int k=1;k<=5;k++)if(search(search,0,k))break;
    assert(!path.empty()&&count==15&&low);
    int best=0;
    for(int e=0;e<2048;e++)if(S[e])best=max(best,inc[e]);
    cout<<7-best;
    for(int a:path)cout<<' '<<a;
    cout<<'\n';
  }
}
