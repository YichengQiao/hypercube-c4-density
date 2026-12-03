#include "../../phase80/broad/geometry.hpp"
int main(int argc,char**argv){
 geometry();int n=atoi(argv[1]);Shapes slots;Shape t(n); long tests=0,weights=0,passed=0;
 while(cin>>t[0]){
  for(int i=1;i<n;i++)cin>>t[i];int mask[128]={};
  for(int e:t)for(int v:{e/8,endv(e)})mask[v]|=1<<(e%8);
  for(int x=0;x<128;x++)if(popcount(unsigned(mask[x]))==2){
    Shape W=t;
    for(int e:t)if(e/8!=x&&endv(e)!=x)W.push_back(e+1024);
    W.push_back(8*x+7);
    for(int i=0;i<7;i++)for(int j=0;j<i;j++)
      if(!(mask[x]&((1<<i)|(1<<j)))){
        auto w=W;w.push_back(edge(x,i)+1024);w.push_back(edge(x,j)+1024);
        int degree[256]={},v[8]={},cnt[16384]={},s[8][2]={},hit[2048]={};++tests;
        for(int e:w){
          hit[e]=1;++degree[e/8];++degree[endv(e)];
          for(int f:squares[e]){
            int d=(cnt[f]^=1)?1:-1;
            v[f/2048]+=d;v[f/256%8]+=d;
          }
          for(int k=0;k<8;k++)if(e%8!=k)s[k][e/8>>k&1]++;
        }
        assert(v[7]==3);
        if(accumulate(v,v+8,0)!=110 || *min_element(v,v+8)<3)continue;
        ++weights;bool skip=false;
        for(int k=0;k<8;k++)if(2*min(s[k][0],s[k][1])+v[k]<2*n+1)skip=true;
        for(int q=0;q<256;q++)if(degree[q]>=4)skip=true;
        if(skip)continue;
        ++passed;slots.insert(canonical(w));
      }
  }
 }
 cerr<<tests<<" "<<weights<<" "<<passed<<" "<<slots.size()<<endl;
 for(auto&w:slots){for(int e:w)cout<<e<<" ";cout<<"\n";}
}
