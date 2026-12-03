// Independent physical check of the two-cut projections.
#include<bits/stdc++.h>
using namespace std;
using V=array<int,24>;using R=array<int,5>;using U=array<unsigned,6>;
int number(int a,int b,int c,int d){return a+64*b+4096*c+262144*d;}
struct Hash{size_t operator()(const R&v)const{
 size_t s=0;for(int x:v)s=(s+x)*1000000007;return s;
}};
using Domain=unordered_map<R,int,Hash>;
void physical(string path,Domain&D){
 ifstream f(path,ios::binary);assert(f);
 U g;
 while(f.read((char*)&g,24)){
   if(all_of(g.begin(),g.end(),[](unsigned x){return popcount(x)<24;}))continue;
   int h[6][6][2]={};
   for(int x=0;x<64;x++)for(int i=0;i<6;i++)if(!(x>>i&1)){
      int slot=x-((x>>(i+1))<<i);
      if(g[i]>>slot&1)for(int j=0;j<6;j++)h[i][j][x>>j&1]++;
   }
   for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(i!=j)
   for(int s:{0,1})for(int t:{0,1}){
      R r;int at=0;
      for(int k=0;k<6;k++)if(k!=i&&k!=j)
         r[at++]=number(h[k][i][s],h[k][i][s^1],h[k][j][t],h[k][j][t^1]);
      sort(r.begin(),r.begin()+4);
      r[4]=number(h[j][i][s],h[j][i][s^1],h[i][j][t],h[i][j][t^1]);
      auto find=D.find(r);if(find!=D.end())find->second=1;
   }
 }
 assert(f.eof());
}
R signature(const V &a,const V &b,int s){
 R r;
 for(int i=0;i<5;i++){
    int k=i+s*5;r[(i+4)%5]=number(a[k],a[k+10],b[k],b[k+10]);
 }
 sort(r.begin(),r.begin()+4);return r;
}
int main(int ac,char**av){
 string d=string(av[1])+"/";ifstream f(d+"room3"),p(d+"both3");assert(f&&p);
 vector<V>A;for(V a;;){for(int&x:a)f>>x;if(!f)break;A.push_back(a);}
 long n=A.size();assert(n==17132);
 set<long> verified;
 for(int i,j;p>>i>>j;)assert(verified.insert(n*i+j).second);
 assert(p.eof());long m=verified.size();
 auto restricted=[](const V&a,const V&b){
    int t=b[5]+b[15];for(int l=0;l<5;l++)t+=a[5+l]+a[15+l];
    return t==129&&a[9]+a[19]==26;
 };
 vector<int> sum;for(const auto&v:A)sum.push_back(number(v[1]+v[11],v[2]+v[12],v[3]+v[13],v[4]+v[14]));
 Domain up,lo;vector<pair<int,int>>all;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(sum[i]==sum[j]){
    auto &a=A[i],&b=A[j];
    if(a[0]+a[10]>b[22]||b[0]+b[10]>a[22]||a[5]+a[15]>b[23]||b[5]+b[15]>a[23])continue;
    int h=b[0]+b[10];for(int k=0;k<5;k++)h+=a[k]+a[k+10];
    if(h<130||h>132)continue;
    assert(a[4]+a[14]>=24);
    up[signature(a,b,0)]=0;
    if(restricted(a,b))lo[signature(a,b,1)]=0;
    all.emplace_back(i,j);
 }
 physical(d+"six",up);physical(d+"six129",lo);
 long high=0;
 for(auto [i,j]:all){
    auto &a=A[i],&b=A[j];
    if(!up.at(signature(a,b,0)))continue;
    high++;
    if(restricted(a,b)&&!lo.at(signature(a,b,1)))continue;
    assert(verified.erase(i*n+j)==1);
 }
 assert(verified.empty());
 cout<<all.size()<<" "<<high<<" "<<m<<"\n";
}
