#include "../../phase72/repeat/engine.hpp"
int main(){
 vector<G> g;G z;
 while(cin>>z[0]){for(int i=1;i<6;i++)cin>>z[i];int k;cin>>k;if(popcount(z[5])==25)g.push_back(z);}
 assert(g.size()==4);
 V p={0,1,2,3,4,5};
 map<int,int>counts;
 do{if(p[4]==4)continue;
    for(int t=0;t<64;t++){
       Move move(p,t);
       for(int a=0;a<4;a++)for(int b=a;b<4;b++){
            G x=base.push(g[a]),y=move.push(g[b]);
            int m=matching(x,y,32);counts[m]++;
       }
    }
 }while(next_permutation(p.begin(),p.begin()+5));
 for(auto [q,u]:counts)cout<<q<<" "<<u<<endl;
}
