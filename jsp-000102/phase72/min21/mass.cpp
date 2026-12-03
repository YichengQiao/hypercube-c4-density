#include<bits/stdc++.h>
using namespace std;
using U=uint32_t;
template<int n>using Graph=array<U,n>;
template<int n>int size(const Graph<n>&g){int c=0;for(auto v:g)c+=popcount(v);return c;}
int drop(int x,int i){const int m=(1<<i)-1;return (x&m)|((x>>1)&~m);}
template<int n>bool mark(const Graph<n>&g,int x,int d){return g[d]>>drop(x,d)&1;}
template<int n>Graph<n-1> shrink(const Graph<n>&g,int i,int sign){
    Graph<n-1> h={};
    for(int x=0;x<(1<<n);x++)if(((x>>i)&1)==sign)for(int d=0;d<n;d++)if(d!=i&&!(x>>d&1)&&mark<n>(g,x,d)){
       int j=d-(d>i);h[j]|=1u<<drop(drop(x,i),j);
    }
    return h;
}
U trans[384][4][256];
void load(){
    int p[4]={0,1,2,3};int ix=0;do{
      for(int a=0;a<16;++a,++ix){
        for(int d=0;d<4;d++){
          U y[8];for(int x=0;x<16;x++)if(!(x>>d&1)){
              int z=a;for(int i=0;i<4;i++)if(x>>i&1)z^=1<<p[i];
              y[drop(x,d)]=1u<<(8*p[d]+drop(z,p[d]));
          }
          for(int t=1;t<256;t++)trans[ix][d][t]=trans[ix][d][t&(t-1)]|y[countr_zero((U)t)];
        }
      }
    }while(next_permutation(p,p+4));assert(ix==384);
}
unordered_map<U,int> cache;
int autos(Graph<4> e){
    U w=e[0]|e[1]<<8|e[2]<<16|e[3]<<24;
    if(cache.count(w))return cache.at(w);
    int m=0;for(auto& t:trans)m+=(w==(t[0][e[0]]|t[1][e[1]]|t[2][e[2]]|t[3][e[3]]));
    assert(m);return cache[w]=m;
}
int count53(Graph<5> g){
   int lo=16,r=0;for(U w:g)lo=min(lo,popcount(w));
   for(int i=0;i<5;i++)if(popcount(g[i])==lo)for(int s:{0,1}){
       Graph<4> t=shrink<5>(g,i,s);if(size<4>(t)*2>53-lo)continue;
       r+=autos(t);
   }
   return r;
}
int main(){
   load();
   Graph<6> g;int id=0;
   while(cin>>g[0]){
       for(int i=1;i<6;i++)cin>>g[i];
       int orbit,freq;cin>>orbit>>freq;
       assert(orbit>0&&46080%orbit==0&&freq>0);
       assert(size<6>(g)==130);
       for(int i=0;i<6;i++)for(int j=0;j<i;j++)for(int x=0;x<64;x++)if(!(x&((1<<i)|(1<<j))))
           assert(!(mark<6>(g,x,i)&&mark<6>(g,x,j)&&mark<6>(g,x+(1<<i),j)&&mark<6>(g,x+(1<<j),i)));
       int m=0,n=0,overlap=0;
       for(int i=0;i<6;i++){
          int v=popcount(g[i]);assert(v>=21);if(v>21)continue;
          for(int s=0;s<2;s++){
             Graph<5> t=shrink<6>(g,i,s);int k=size<5>(t);
             assert(53<=k&&k<=56);
             if(k==53){n++;m+=count53(t);}
             if(k==54)overlap++;
          }
       }
       assert(n&&m==freq*(46080/orbit));
       cout<<id++<<" "<<n<<" "<<overlap<<"\n";
   }
}
