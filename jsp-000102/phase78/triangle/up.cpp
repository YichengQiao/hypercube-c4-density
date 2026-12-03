#include<bits/stdc++.h>
using namespace std;
int main(){
 mt19937 g(7888);array<int,256> init={};
 int p[256];iota(p,p+256,0);
 for(int x=0;x<6;x++)for(int i:{6,7,3+(x==4)}){if(x==5&&i<6)continue;
   int y=x^(1<<i); p[y]=x;init[y]=1^(__builtin_parity(x));}
 map<int,vector<int>> A;
 for(int i=0;i<256;i++)A[p[i]].push_back(i);
 vector<vector<int>> C;for(auto& [u,v]:A)C.push_back(v);
 int best=0;
 for(int rd=0;rd<600;rd++){
   int n=476;auto b=init;
   for(int t=0;t<50000;t++){
     auto& v=C[g()%C.size()];
     int diff=0;
     for(int x:v)for(int a=1;a<256;a*=2){int y=x^a;
       if(p[x]!=p[y])diff+=1-2*(__builtin_parity(x&(a-1))^b[x]^b[y]);}
     if(diff<0&&double(g())/4294967296.>=exp(diff/(.05+1.5*(50000-t)/50000)))continue;
     for(int x:v)b[x]^=1;
     n+=diff;if(n>best){
       cout<<n<<" ";for(int x:b)cout<<x; cout<<"\n";best=n;
     }
   }
 }
}
