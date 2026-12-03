#include "engine.hpp"
int addr(U x){return (x&31)+(popcount(x)&1?0:32);}
int main(){
 V p={0,1,2,3,4,5};
 mt19937 rng(340184);int n=0;
 do{for(int t=0;t<64;t++){
       Move r(p,t);G g;for(U &w:g)w=rng();
       assert(r.pull(r.push(g))==base.push(g));n++;
 }}while(next_permutation(p.begin(),p.end()));
 cout<<"signed_changes "<<n<<endl;
 array<W,256>bits;
 for(int x=0;x<256;x++){
   W m=0;for(int y=0;y<8;y++)if(x>>y&1)m|=1ull<<addr(y);bits[x]=m;
 }
 long tests=0;
 for(int G3=0;G3<4096;G3++){
    G g={};int pos=0;vector<int> edges;
    for(int d=0;d<3;d++)for(U x=0;x<8;x++)if(!(x>>d&1)){
       int y=x^(1<<d);if(G3>>pos&1){
           g[d]|=1u<<(popcount(x)%2?x:y);
           edges.push_back((1<<x)|(1<<y));
       }
       ++pos;
    }
    array<int,256> alpha={};array<bool,256> valid={};
    Graph k(g);
    for(int x=0;x<256;x++){
       valid[x]=!any_of(edges.begin(),edges.end(),[&](int e){return (e&x)==e;});
       if(valid[x])alpha[x]=popcount((U)x);
       else for(int r=x;r;r&=r-1)alpha[x]=max(alpha[x],alpha[x^(r&-r)]);
       W E=k.exposed(bits[x]);assert(!(E&~bits[x]));
       assert(popcount(bits[x])+popcount(E)==2*alpha[x]);
       for(int a=x;a;a=(a-1)&x)if(valid[a])assert(popcount(E&~bits[a])+popcount(bits[a])<=alpha[x]);
       tests++;
    }
    for(int k=0;k<=4;k++)assert(matching(g,g,k)==min(k+1,8-alpha[255]));
 }
 cout<<"induced_Q3_graphs "<<tests<<endl;
}
