#include<bits/stdc++.h>
using namespace std;
using Q=array<int,5>; using A=array<Q,4>;using G=array<unsigned,6>;
int mass(const Q &a){return accumulate(a.begin(),a.end(),0);}
int pack(int a,int b,int c,int d){return (((a<<5|b)<<5|c)<<5|d);}
Q key(const Q&a,const Q&b,const Q&c,const Q&d){
  Q s;for(int i=0;i<5;i++)s[i]=pack(a[i],b[i],c[i],d[i]);
  sort(s.begin()+1,s.end());return s;
}
struct Hash{size_t operator()(Q const&x)const{size_t a=0;for(int i:x)a=a*1000007+i;return a;}};
int main(int ac,char**av){
 vector<A> W; vector<array<int,4>> C;
 map<Q,vector<int>> rows;
 for(A a;;){
   for(auto &q:a)for(int &x:q)cin>>x;
   if(!cin)break;
   array<int,4> c;for(int &x:c)cin>>x;
   Q sig;sig[0]=0; for(int i=1;i<=4;i++)sig[i]=a[0][i]+a[2][i];
   rows[sig].push_back(W.size());W.push_back(a);C.push_back(c);
 }
 unordered_map<Q,int,Hash> hit;
 vector<pair<int,int>> pairs;
 for(auto&[sig,ids]:rows)for(int i:ids)for(int j:ids){
      A a=W[i],b=W[j];int x=a[0][0]+a[2][0],y=b[0][0]+b[2][0];
      if(x>C[j][2]||40-x>C[j][3]||y>C[i][2]||40-y>C[i][3])continue;
      int t=mass(sig)+x+y;
      if(t<130||t>132)continue; // orient the high side at x=0
      auto s=key(a[0],a[2],b[0],b[2]);
      hit[s]=0;pairs.push_back({i,j});
 }
 cerr<<"pairs oriented high at zero "<<pairs.size()<<" requests "<<hit.size()<<"\n";
 // The request set is invariant under interchanging cuts and reversing
 // either cut (but not the high side). Register all eight after a hit.
 unordered_set<Q,Hash> matching;
 unsigned mask[5]={};
 for(int j=0;j<5;j++)for(int k=0;k<32;k++)if(!(k>>j&1))mask[j]|=1U<<k;
 ifstream f(av[1],ios::binary);G g;
 long size=0,yes=0,views=0;
 while(f.read((char*)&g,24)){
   int h[6][6];Q a,b,c,d;int t[6];
   size++;
   for(int k=0;k<6;k++)t[k]=popcount(g[k]);
   if(*max_element(t,t+6)<24)continue;
   for(int i=0;i<6;i++)for(int k=0;k<6;k++)if(k!=i)h[k][i]=popcount(g[k]&mask[i-(k<i)]);
   bool used=false;
   for(int i=0;i<6;i++)for(int j=0;j<i;j++){
      a[0]=h[j][i];b[0]=t[j]-a[0];
      c[0]=h[i][j];d[0]=t[i]-c[0];
      for(int k=0,l=1;k<6;k++)if(k!=i&&k!=j){
          a[l]=h[k][i];b[l]=t[k]-a[l];c[l]=h[k][j];d[l]=t[k]-c[l];l++;
      }
      Q s=key(a,b,c,d);
      auto p=hit.find(s);
      if(p==hit.end())continue;
      used=true;views++;p->second++;
   }
   yes+=used;
 }
 // Verify the request closure on every key, lifting observed orientations.
 for(auto&[q,n]:hit){
    Q a,b,c,d;
    for(int j=0;j<5;j++){a[j]=q[j]>>15;b[j]=q[j]>>10&31;c[j]=q[j]>>5&31;d[j]=q[j]&31;}
    for(int r=0;r<2;r++,swap(a,b))
    for(int s=0;s<2;s++,swap(c,d))for(Q k:{key(a,b,c,d),key(c,d,a,b)}){
        assert(hit.count(k));
        if(n)matching.insert(k);
    }
 }
 cerr<<"atlas "<<size<<" graphs used "<<yes<<" views "<<views<<" keys "<<matching.size()<<"\n";
 long total=0;set<int>covered;
 map<pair<int,int>,int> stats;
 ofstream out(av[2]);
 for(auto [i,j]:pairs){
    auto a=W[i],b=W[j];
    if(!matching.count(key(a[0],a[2],b[0],b[2])))continue;
    int t=mass(a[0])+mass(a[2])+b[0][0]+b[2][0],h=a[0][4]+a[2][4];
    total++;covered.insert(i);stats[{t,h}]++;
    out<<i<<" "<<j<<"\n";
 }
 cerr<<"pairs "<<total<<" first-cut arrays "<<covered.size()<<"\n";
 for(auto [k,n]:stats)cerr<<k.first<<" "<<k.second<<" "<<n<<"\n";
}
