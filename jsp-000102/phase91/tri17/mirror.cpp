#include <iostream>
#include <array>
#include <cassert>
using namespace std;
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 array<int,17>w;
 while(cin>>w[0]){
   for(int j=1;j<17;j++)cin>>w[j];
   bool edited[2048]={};for(int e:w){assert(0<=e&&e<2048&&!edited[e]);edited[e]=1;}
   int skip=8;
   for(int k=0;k<8;k++){
     bool used[256]={},ok=true;
     for(int e:w)if(e%8!=k){
        int x=e/8,y=x^(1<<(e%8));
        assert(x<y);
        if(used[x]||used[y]){ok=false;break;}
        used[x]=used[y]=1;
        int n=0;for(int a=0;a<8;a++)if(a!=k&&a!=e%8)n+=edited[e^(8<<a)];
        if(n>1){ok=false;break;}
     }
     if(ok){skip=k;break;}
   }
   cout<<skip<<'\n';
 }
}
