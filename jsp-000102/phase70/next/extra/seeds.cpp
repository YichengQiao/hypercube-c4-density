#include "common.h"
int main(){
 init();
 set<G> roots,canon;
 for(auto &[f,tab]:lookup){
   if(n(f)!=56)continue;
   for(auto &[t,c,u]:tab)if(t==132)roots.insert(c);
 }
 for(auto g:roots){
     G a=g;
     for(auto &p:maps)a=min(a,p(g));
     canon.insert(a);
 }
 for(auto x:canon){
     cout<<n(x);for(int z:x)cout<<" "<<z;cout<<"\n";
 }
}
