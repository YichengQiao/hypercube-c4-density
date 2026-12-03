// Bounded positive-control finder. Every result is verified by the small independent Python checker.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 int tries=argc>1?stoi(argv[1]):60, steps=argc>2?stoi(argv[2]):50000;
 array<unsigned,256> pairbits{}; array<int,28>P{};int n=0;
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){int d=1<<i|1<<j;P[n]=d;for(int m=0;m<256;m++)if((m&d)==d)pairbits[m]|=1u<<n;n++;}
 array<int,256> source{},m{},bestm{};int a,b;
 while(cin>>a>>b){source[a]|=a^b;source[b]|=a^b;}
 vector<int>X,options[256];mt19937 rng(650466);
 auto root=[](int x){return x==0||x==15||x==243;};
 for(int x=0;x<256;x++)if(popcount(unsigned(x))%2==0){X.push_back(x);
 for(int v=0;v<256;v++)if(popcount(unsigned(v))==5){
 bool good=true;for(int d:P)if(root(x^d)&&(d&v)==d)good=false;
 if(good)options[x].push_back(v);}}
 int best=10000;
 for(int r=0;r<tries;r++){
  for(int x:X){if(root(x)){m[x]=255;continue;}
   shuffle(options[x].begin(),options[x].end(),rng);
   m[x]=*min_element(options[x].begin(),options[x].end(),[&](int a,int b){return popcount(unsigned(a^source[x]))<popcount(unsigned(b^source[x]));});}
  array<unsigned,256> bad{};
  for(int x:X)for(int i=0;i<28;i++)if((m[x^P[i]]&P[i])==P[i])bad[x]|=1u<<i;
  vector<int>active;
  for(int s=0;s<steps;s++){
   active.clear();int conflicts=0;
   for(int x:X){int c=popcount(bad[x]&pairbits[m[x]]);conflicts+=c;if(c>0&&!root(x))active.push_back(x);}
   if(conflicts<best){best=conflicts;bestm=m;}
   if(!conflicts){cerr<<"feasible restart "<<r<<" step "<<s<<"\n";
    shuffle(X.begin(),X.end(),rng);for(int x:X)if(!root(x))for(int i=0;i<8;i++)if(!(m[x]>>i&1)){
      int t=m[x]|1<<i;if(!bool(bad[x]&pairbits[t])){
       unsigned dif=pairbits[t]^pairbits[m[x]];m[x]=t;for(;dif;dif&=dif-1){int j=countr_zero(dif);bad[x^P[j]]|=1u<<j;} break;}}
    for(int x:X)for(int i=0;i<8;i++)if(m[x]>>i&1)cout<<x<<" "<<(x^1<<i)<<"\n";
    return 0;}
   int x=active[rng()%active.size()],win=-1,low=1000,count=0;bool random=rng()%100<4;
   for(int v:options[x])if(v!=m[x]){
     int val=random?0:popcount(pairbits[v]&bad[x]);
     if(val<low){low=val;count=0;}if(val==low&&rng()%++count==0)win=v;}
   unsigned dif=pairbits[win]^pairbits[m[x]];m[x]=win;
   for(;dif;dif&=dif-1){int j=countr_zero(dif);bad[x^P[j]]^=1u<<j;}
  }
 }
 cerr<<"best remaining physical squares "<<best/2<<"\n";
 return 1;
}
