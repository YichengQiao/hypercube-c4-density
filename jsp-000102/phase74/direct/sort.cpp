#include "../../phase72/repeat/engine.hpp"
int main(){
 W h;G b[2];V q;
 while(cin>>h){
    for(auto&a:b)for(auto &w:a)cin>>w;for(auto&i:q)cin>>i;assert(cin&&q[5]==37);
    V idx={0,1,2,3,4,5};stable_sort(idx.begin(),idx.end()-1,[&](int i,int j){return q[i]<q[j];});
    W out=0;G g[2]={};
    for(int k=0;k<64;k++){
      int x=0;for(int d=0;d<6;d++)x|=(k>>d&1)<<idx[d];out|=((h>>x)&1)<<k;
      for(int d=0;d<6;d++)if(!(k>>d&1)){
          auto slot=[](int x,int i){return (x%(1<<i))|(x>>(i+1)<<i);};
          for(int j=0;j<2;j++)g[j][d]|=((b[j][idx[d]]>>slot(x,idx[d]))&1)<<slot(k,d);
      }
    }
    cout<<out;for(auto a:g)for(U w:a)cout<<" "<<w;for(int i:idx)cout<<" "<<q[i];cout<<"\n";
 }
}
