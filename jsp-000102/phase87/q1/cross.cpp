#include<bits/stdc++.h>
using namespace std;
using P=array<int,4>;
int main(){
 int nb,nt,n,c;cin>>nb>>nt>>n>>c;
 auto read4=[](){int v=0;for(int i=0;i<4;i++){int x;cin>>x;v=v*64+x;}return v;};
 vector<int>w(nb),d(nb);vector<set<int>>tiles(nb);
 for(int i=0;i<nb;i++){cin>>d[i];w[i]=read4();}
 while(nt--){int i;cin>>i;tiles.at(i).insert(read4());}
 map<P,bool>cache;
 auto grid=[&](int x,int y,int p,int q){
    assert(w[x]+w[y]==w[p]+w[q]);
    P k{x,y,p,q};
    auto it=cache.find(k);
    if(it!=cache.end())return it->second;
    // θ is the four-count vector in the tile at b=c=0.
    for(int z:tiles[x])if(tiles[p].count(z)&&tiles[q].count(w[x]-z)&&tiles[y].count(w[p]-z))
       return cache[k]=true;
    return cache[k]=false;
 };
 vector<P>Q(n),C(n);
 map<int,vector<int>>by;
 for(int i=0;i<n;i++){
    for(int &x:Q[i])cin>>x;
    for(int &x:C[i])cin>>x;
    by[w[Q[i][0]]+w[Q[i][2]]].push_back(i);
 }
 auto link=[&](int i,int a){return d[Q[i][a]]+d[Q[i][a+2]];};
 vector<vector<int>>other(n);
 for(auto &[key,list]:by)for(int i:list)for(int j:list)if(j>=i){
    bool ok=true;
    for(int a=0;a<2&&ok;a++){
       ok=link(i,a)<=C[j][2+a]&&link(j,a)<=C[i][2+a]&&grid(Q[i][a],Q[i][a+2],Q[j][a],Q[j][a+2]);
    }
    if(ok){other[i].push_back(j);if(i!=j)other[j].push_back(i);}
 }
 for(int k=0;k<c;k+=2){
    vector<P>A[2];
    for(int o=0;o<2;o++){
       int ct;cin>>ct;
       A[o].resize(n,P{-1,-1,0,0});
       while(ct--){int j;cin>>j;cin>>A[o][j][0]>>A[o][j][1];}
    }
    for(int i=0;i<n;i++){
       auto &x=A[0][i];if(x[0]<0)continue;
       for(int j:other[i]){
          auto &y=A[1][j];if(y[0]<0||max(x[0],y[0])+max(x[1],y[1])>43)continue;
          for(int a=0;a<2;a++){x[a+2]=max(x[a+2],link(j,a));y[a+2]=max(y[a+2],link(i,a));}
       }
    }
    for(int o=0;o<2;o++){
       cout<<k+o;
       for(int j=0;j<n;j++)if(A[o][j][2])cout<<' '<<j<<' '<<A[o][j][2]<<' '<<A[o][j][3];
       cout<<'\n';
    }
 }
}
