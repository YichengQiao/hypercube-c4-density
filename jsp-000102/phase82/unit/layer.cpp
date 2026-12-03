#include "../../phase80/broad/geometry.hpp"
int main(int argc,char**argv){
  geometry();
  int d=atoi(argv[1]),m=d<=26?7:8;
  Shape B(m);
  while(cin>>B[0]){
    for(int i=1;i<m;i++)cin>>B[i];
    auto test=[&](int f){
      int deg[128]={},par[16384]={};
      Shape w;
      for(int e:B)if(e!=f){
        deg[e/8]++;deg[endv(e)]++;
        for(int j:squares[e])par[j]^=1;
        w.push_back(e);w.push_back(e+1024);
      }
      assert(w.size()==14);
      if(*max_element(deg,deg+128)>3)return;
      // Check for explicit shorter 7-dimensional two- and three-site switches.
      for(int x=0;x<128;x++) if(deg[x]==3){
        int n=0;
        for(int i=0;i<7;i++){
          int z=edge(x,i);
          if(deg[x^(1<<i)]==3 && (z==f||!binary_search(B.begin(),B.end(),z)))n++;
        }
        if(n>=2)return;
      }
      auto extra=[&](int v){
        int c=0;
        for(int j:squares[v])if(j/256%8!=7)c+=par[j];
        if(c!=d-24)return;
        w.push_back(v+1024);
        for(int q:w)cout<<q<<' ';cout<<"\n";
        w.pop_back();
      };
      if(f>=0)extra(f);
      else for(int v:all_edges)if(endv(v)<128&&!binary_search(B.begin(),B.end(),v))extra(v);
    };
    if(m==7)test(-1);else for(int f:B)test(f);
  }
}
