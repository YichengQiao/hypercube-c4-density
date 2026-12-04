#include<bits/stdc++.h>
using namespace std;
using W=uint32_t;
using V=array<W,6>;
using P=array<int,6>;
const P id{0,1,2,3,4,5};
W masks[6];
int shift(int d){return (1<<d)&31;}
inline W flip(W u,int d){return ((u&masks[d])<<shift(d))|((u&~masks[d])>>shift(d));}
P order(V q){
 P a=id;sort(a.begin(),a.end(),[&](int i,int j){return tie(q[i],i)<tie(q[j],j);});
 return a;
}
V graph(V g,P a){
 V f{};
 for(unsigned k=0;k<32;k++){
    int x=k+32*(popcount(k)&1),t=0;
    for(int j=0;j<6;j++)t|=((x>>j)&1)<<a[j];
    for(int j=0;j<6;j++){
       int h=a[j],i=t%(1<<h)+((t>>(h+1))<<h);
       f[j]|=(g[h]>>i&1u)<<k;
    }
 }
 return f;
}
void insert(V f,vector<V>&bank){
 V frames[64];frames[0]=f;
 for(int j=0;j<6;j++)frames[32][j]=flip(f[j],j);
 for(int y:{0,32})for(int d=0;d<5;d++)for(int t=0;t<(1<<d);t++){
    for(int j=0;j<6;j++)frames[y+t+(1<<d)][j]=flip(frames[y+t][j],d);
 }
 bank.insert(bank.end(),frames,frames+64);
}
int best=33;
long trials=0,searches=0;
int value(V c){
 trials++;
 W l=0,r=0;
 for(int j=0;j<6;j++){
   W w=c[j]&~l&~flip(r,j);
   l|=w;r|=flip(w,j);
 }
 if(popcount(l)>=best)return best;
 W z[6];
 l=r=0;
 for(int j=5;j>=0;j--){
    W w=c[j]&~l&~flip(r,j);
    z[j]=w;l|=w;r|=flip(w,j);
 }
 int m=popcount(l);if(m>=best)return best;
 searches++;
 W adj[32]={};int mate[32];
 for(int j=0;j<6;j++){
    for(W w=c[j];w;w&=w-1){
       int x=countr_zero(w);adj[x]|=1u<<(x^shift(j));
    }
    for(W w=z[j];w;w&=w-1){
       int x=countr_zero(w);mate[x^shift(j)]=x;
    }
 }
 W free=~r,seen;
 auto dfs=[&](auto&&rec,int x)->bool{
    if(W w=adj[x]&free){int y=countr_zero(w);free^=1u<<y;mate[y]=x;return true;}
    while(W w=adj[x]&~seen){
       int y=countr_zero(w);seen|=1u<<y;
       if(rec(rec,mate[y])){mate[y]=x;return true;}
    }
    return false;
 };
 for(W w=~l;w;w&=w-1){
    seen=0;if(dfs(dfs,countr_zero(w))&&++m==best)return m;
 }
 return m;
}
V counts(V g){V q;for(int i=0;i<6;i++)q[i]=popcount(g[i]);return q;}
struct Row{int lower,limit,i;};
int main(int ac,char**av){
 for(int i=0;i<6;i++)for(int j=0;j<32;j++)if(!(j>>i&1))masks[i]|=1u<<j;
 map<V,map<V,vector<Row>>>query;
 V a,g;int ix=0,b,c;vector<int>res;
 while(cin>>b>>c){
    for(auto&x:a)cin>>x;
    for(auto&x:g)cin>>x;
    V f=graph(g,order(a));
    sort(a.begin(),a.end());
    query[a][f].push_back({b,c,ix++});res.push_back(-1);
 }
 map<V,vector<V>>atlas;
 map<V,long>cnt;
 ifstream file(av[1],ios::binary);
 W n,z;
 while(file.read((char*)&g,24)){
    file.read((char*)&n,4);file.read((char*)&z,4);
    assert(file.good());
    a=counts(g);sort(a.begin(),a.end());
    if(query.count(a))atlas[a].push_back(g),cnt[a]+=n;
 }
 assert(file.eof());
 long nb=0,np=0;
 for(auto&[q,Q]:query){
    vector<V>bank;
    int perm=0;
    for(auto g:atlas[q]){
        int it=0;
        V u=counts(g);P p=id;
        do{
           bool yes=true;
           for(int i=0;i<6;i++)if(u[p[i]]!=q[i]){yes=false;break;}
           if(yes){insert(graph(g,p),bank);it++;}
        }while(next_permutation(p.begin(),p.end()));
        assert(!perm||perm==it);perm=it;
    }
    if(bank.size()*720!=cnt[q]*perm){
      sort(begin(bank),end(bank));
      bank.erase(unique(begin(bank),end(bank)),end(bank));
    }
    assert(!bank.empty()&&bank.size()*720==cnt[q]*perm);
    nb+=bank.size();
    for(auto &[f,v]:Q){
       int low=40;best=0;
       for(auto e:v)best=max(best,1+e.limit),low=min(low,e.lower);
       for(auto g:bank){
           V h;for(int j=0;j<6;j++)h[j]=f[j]&g[j];
           best=min(best,value(h));if(best<=low)break;
       }
       for(auto e:v)res[e.i]=max(best,e.lower);
       ++np;
    }
 }
 for(auto q:res){assert(q>0);cout<<q<<'\n';}
 cerr<<nb<<" "<<np<<" "<<trials<<" "<<searches<<"\n";
}
