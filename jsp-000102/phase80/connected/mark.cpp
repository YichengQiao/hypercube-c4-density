#include "../../phase80/broad/geometry.hpp"
int main(){
 geometry();Shape s(15);int count=0;long long live=0;
 while(cin>>s[0]){
  for(int i=1;i<15;i++)cin>>s[i];int f[16384]={},deg[256]={};
  for(int i=0;i<15;i++){
    int e=s[i];deg[e/8]++;deg[endv(e)]++;for(int j:squares[e])f[j]|=1<<i;
  }
  auto pc=[](int x){return popcount((unsigned)x);};
  vector<int> fs;int deletable=0;
  for(int v:f)if(pc(v)>=2)fs.push_back(v);
  for(int i=0;i<15;i++){
    int n=0;
    for(int j:squares[s[i]])n+=pc(f[j])%2==0;
    if(n>=2)deletable|=1<<i;
  }
  vector<int> kept;
  assert(fs.size()<=26);
  int ray[15]={},odd=0;
  for(unsigned j=0;j<fs.size();j++){
    if(pc(fs[j])%2)odd|=1<<j;
    for(int i=0;i<15;i++)if(fs[j]>>i&1)ray[i]|=1<<j;
  }
  int touched[32768],par[32768],sing[32768];
  touched[0]=sing[0]=0;par[0]=odd;
  for(int m=(-deletable)&deletable; m; m=(m-deletable)&deletable){
   int b=ray[countr_zero((unsigned)m)],q=m&(m-1);
   touched[m]=touched[q]|b;par[m]=par[q]^b;
   sing[m]=(sing[q]&~b)|(b&~touched[q]);
   int r=pc(m); if(r<5||r>7)continue;
   if(pc(touched[m]&par[m])<1+3*r)continue;
   bool ok=true; for(int a=m;a;a&=a-1)
    if(pc(ray[countr_zero((unsigned)a)]&par[m]&sing[m])<2){ok=false;break;}
   if(ok)kept.push_back(m);
  }
  if(!kept.empty()){
   cout<<count<<" "<<kept.size();for(int e:s)cout<<" "<<e;for(int m:kept)cout<<" "<<m;cout<<"\n";
  }
  live+=kept.size();
  count++;
 }
 cerr<<count<<" "<<live<<endl;
}
