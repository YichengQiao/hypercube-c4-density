#include "../../phase80/broad/geometry.hpp"
// Fix either short or long horizontal word and insert or erase one edge.
int main(int argc,char**argv){
 geometry();int a=atoi(argv[1]),n=a<=26?8:9;
 Shapes out; Shape A(n); long raw=0,passes=0;
 while(cin>>A[0]){
   for(int i=1;i<n;++i)cin>>A[i];
   int c[16384]={},d[128]={};
   for(int e:A){++d[e/8];++d[endv(e)];for(int f:squares[e])c[f]^=1;}
   if(n==8&&*max_element(d,d+128)>3)continue;
   for(int e:n==8?all_edges:A){
     if(endv(e)>=128 || (n==8&&binary_search(A.begin(),A.end(),e)))continue;
     int loss=0;for(int f:squares[e])if(f/256%8!=7)loss+=c[f];
     if((n==8?a:54-a)+6-2*loss!=(n==8?54-a:a))continue;
     ++raw;
     Shape w;
     for(int t:A)if(t!=e){w.push_back(t);w.push_back(t+1024);}
     w.push_back(e+1024);
     assert(w.size()==17);
     int deg[256]={},hit[2048]={},ff[16384]={},side[8][2]={},D[8]={};
     for(int t:w){
        hit[t]=1; deg[t/8]++;deg[endv(t)]++;
        for(int f:squares[t]){
           int s=(ff[f]^=1)?1:-1;D[f/256%8]+=s;D[f/2048]+=s;
        }
        for(int i=0;i<8;i++)if(t%8!=i)side[i][t/8>>i&1]++;
     }
     assert(D[7]==1&&accumulate(D,D+8,0)==110);
     bool no=false;
     for(int i=0;i<8;i++)if(2*min(side[i][0],side[i][1])+D[i]<17)no=true;
     if(no)continue;
     // Test short-side improvements by a point, adjacent pair or adjacent triple.
     for(int x=0;x<128;x++)if(deg[x]>=3){
        if(deg[x]>3)no=true;
        int q=0;
        for(int i=0;i<7;i++)q+=deg[x^(1<<i)]>=3&&!hit[edge(x,i)];
        if(q>=2)no=true;
     }
     if(no)continue;
     ++passes;out.insert(canonical(w));
   }
 }
 cerr<<raw<<" "<<passes<<" "<<out.size()<<endl;
 for(auto&w:out){for(int e:w)cout<<e<<" ";cout<<"\n";}
}
