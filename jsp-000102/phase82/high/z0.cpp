#include "../../phase80/broad/geometry.hpp"
// B the larger horizontal word of size m=9 or 10, b defects.
// Exactly 7 common edits. Try each possible extension of this intersection to A.
int main(int argc,char**argv){
 geometry();int m=atoi(argv[1]),n=17-m,b=atoi(argv[2]);
 Shapes out; Shape B(m); long raw=0,passes=0;
 while(cin>>B[0]){
   for(int i=1;i<m;++i)cin>>B[i];
   int d[128]={},st[128]={};
   for(int e:B)for(int v:{e/8,endv(e)}){d[v]++;st[v]|=1<<(e%8);}
   for(unsigned M=0;M<1u<<m;++M)if(popcount(M)==7){
     int degree[128]={},a=0;bool ff[16384]={}; Shape C;
     for(int j=0;j<m;j++)if((M>>j)&1){
        int e=B[j];C.push_back(e);++degree[e/8];++degree[endv(e)];
        for(int f:squares[e])if(f/256%8!=7)a+=(ff[f]^=1)?1:-1;
     }
     if(*max_element(degree,degree+128)>3)continue;
     auto put=[&](int e){
      ++raw;Shape w=C;for(int f:B)w.push_back(f+1024);if(e>=0)w.push_back(e);
      int side[8][2]={},D[8]={};bool hh[16384]={};
      for(int t:w){
        for(int f:squares[t]){
           int s=(hh[f]^=1)?1:-1;D[f/256%8]+=s;D[f/2048]+=s;
        }
        for(int i=0;i<8;i++)if(t%8!=i)side[i][t/8>>i&1]++;
      }
      assert(D[7]==3&&accumulate(D,D+8,0)==110);
      for(int i=0;i<7;i++)if(D[i]<3||2*min(side[i][0],side[i][1])+D[i]<17)return;
      ++passes;out.insert(canonical(w));
     };
     if(n==7){if(a+b==52)put(-1);continue;}
     if(abs(a+b-52)>6)continue;
     for(int e:all_edges)if(endv(e)<128&&degree[e/8]<3&&degree[endv(e)]<3&&!(st[e/8]>> (e%8)&1)){
        int l=0;for(int f:squares[e])if(f/256%8!=7)l+=ff[f];
        if(a+6-2*l+b==52)put(e);
     }
   }
 }
 cerr<<raw<<" "<<passes<<" "<<out.size()<<endl;
 for(auto&w:out){for(int e:w)cout<<e<<" ";cout<<"\n";}
}
