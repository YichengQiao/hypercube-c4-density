#include<bits/stdc++.h>
using namespace std;
using V=array<int,10>;
using G=array<unsigned,6>;
int main(){
 // concatenate the unweighted 130,131,132 representatives.
 G g;map<V,int>b;
 unsigned mask[5]={};
 for(int k=0;k<32;k++)for(int i=0;i<5;i++)if(!((k>>i)&1))mask[i]|=1u<<k;
 while(cin.read((char*)&g,24)){
  for(int j=0;j<6;j++){
    array<pair<int,int>,5>pairs;
    for(int i=0;i<6;i++)if(i!=j){
      auto m=mask[j-(i<j)];
      pairs[i-(j<i)]={popcount(g[i]&m),popcount(g[i]&~m)};
    }
    sort(pairs.begin(),pairs.end());
    V x;for(int i=0;i<5;i++){x[2*i]=pairs[i].first;x[2*i+1]=pairs[i].second;}
    auto&u=b[x];u=max(u,popcount(g[j]));
  }
 }
 for(auto[x,n]:b){for(int t:x)cout<<t<<" ";cout<<n<<"\n";}
}
