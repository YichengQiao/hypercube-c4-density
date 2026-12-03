#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
using F=array<int,4>;
using S=array<U,11>;
vector<F> faces;
S star[448];
array<vector<int>,448> touch;
int low(int x,int i){return x% (1<<i)+((x>>(i+1))<<i);}
int edge(int x,int i){return 64*i+low(x,i);}
void geometry(){
 for(int i=0;i<7;i++)for(int j=0;j<i;j++)for(int x=0;x<128;x++){
   if(x&((1<<i)|(1<<j)))continue;
   F f{edge(x,i),edge(x,j),edge(x+(1<<i),j),edge(x+(1<<j),i)};
   int z=faces.size();faces.push_back(f);
   for(int e:f){star[e][z/64]|=1ULL<<(z%64);touch[e].push_back(z);}
 }
 assert(faces.size()==672);
}
int weight(const S&s){int w=0;for(auto b:s)w+=popcount(b);return w;}
int test(const S&s,int i){return s[i/64]>>(i%64)&1;}
int nodes;
vector<int> path;
bool search(S d,int n){
 nodes++;
 int w=weight(d);
 if(!w)return true;
 if(w>6*n)return false;
 int a=0;while(d[a]==0)++a;
 int z=64*a+countr_zero(d[a]);
 F order=faces[z];
 for(int e:order){
   S u=d;
   for(int i=0;i<11;i++)u[i]^=star[e][i];
   if(search(u,n-1)){path.push_back(e);return true;}
 }
 return false;
}
int main(int ac,char**av){
 geometry();int lim=atoi(av[1]);int mx=0,nt=0;long total=0;
 map<pair<int,int>,int> hist;string row;
 while(getline(cin,row)){
  istringstream in(row);
  int id,c,a,b;in>>id>>c>>a>>b;
  array<U,7> g={};
  for(int j=0;j<12;j++){U w;in>>w;g[j%6]|=w<<(32*(j/6));}
  while(in>>g[6]){
    S D={};int i=0;
    for(auto f:faces){
       int k=0;for(int e:f)k+=g[e/64]>>(e%64)&1;
       assert(k<=3);
       if(k%2==0)D[i/64]|=1ULL<<(i%64);
       i++;
    }
    int w=weight(D);int r=0;nodes=0;
    if(lim<0)r=-1;
    else{
       path.clear();
       for(;r<=lim;r++)if(search(D,r))break;
       if(r<=lim){
         assert(path.size()==r);
         auto h=g;
         for(int e:path)h[e/64]^=1ULL<<(e%64);
         for(auto f:faces){
           int v=0;for(int e:f)v+=h[e/64]>>(e%64)&1;
           assert(v%2==1);
         }
       }
    }
    total+=nodes;mx=max(mx,nodes);nt++;++hist[{w,r}];
  }
 }
 cerr<<nt<<" "<<mx<<" "<<total<<"\n";
 for(auto[k,v]:hist)cout<<k.first<<" "<<k.second<<" "<<v<<"\n";
}
