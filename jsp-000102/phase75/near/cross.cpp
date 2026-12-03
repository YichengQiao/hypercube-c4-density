#include <bits/stdc++.h>
using namespace std;
using U=unsigned;
using W=uint64_t;
using G=array<U,6>;
using P=array<int,6>;
struct R{G g;W n;};
// even x and odd y both indexed by their upper five bits
G relabel(const G &g,P p,U t){
 G out{};
 for(int j=0;j<6;++j)for(U z=g[j];z;z&=z-1){
    U e=countr_zero(z);int x=2*e+(popcount(e)&1),y=t;
    for(int l=0;l<6;++l)if(x>>l&1)y^=1<<p[l];
    if(popcount(t)&1)y^=1<<p[j];
    out[p[j]]|=1u<<(y/2);
 }
 return out;
}
vector<R> load(int q){
 int n;cin>>n;vector<R>res;
 while(n--){
   G g;for(int j=0;j<6;++j){
     U src;cin>>src;g[j]=0;
     for(int y=0;y<64;++y)if(!(popcount(unsigned(y))&1)){
         int idx=(y&((1<<j)-1))|((y>>(j+1))<<j);
         if(src>>idx&1)g[j]|=1u<<(y>>1);
     }
   }
   P p;int r=0;
   for(int j=0;j<6;j++)p[j]=popcount(g[j])==q?5:r++;
   unsigned weight;cin>>weight;assert(r==5&&46080%weight==0&&weight%6==0);
   res.push_back({relabel(g,p,0),weight/6});
 }
 return res;
}
template<int J> U twist(U z){
 if constexpr(!J)return z;
 else{
   constexpr int d=1<<(J-1);
   constexpr U mask=UINT_MAX/((1u<<d)+1);
   return ((z&mask)<<d)|((z>>d)&mask);
 }
}
template<int...I> bool bad(const G&g){
 U a=UINT_MAX,b=UINT_MAX;
 auto use=[&]<int i>(){U f=a&g[i]&twist<i>(b);a^=f;b^=twist<i>(f);};
 (use.template operator()<I>(),...);
 return popcount(a)<6;
}
int solve(const G&g){
 U adj[32]={};int prev[32];fill_n(prev,32,-1);
 for(int d=0;d<6;++d)for(U b=g[d];b;b&=b-1){
    int i=countr_zero(b);adj[i]|=1u<<(i^((1<<d)>>1));
 }
 U free=UINT_MAX,visited;
 auto path=[&](auto &&self,int i)->bool{
    if(auto e=free&adj[i]){
       int j=countr_zero(e);free^=1u<<j;prev[j]=i;return true;
    }
    for(auto e=adj[i]&~visited;e;e&=e-1){
       int j=countr_zero(e);
       if(!(visited>>j&1)){
          visited|=1u<<j;
          if(self(self,prev[j])){prev[j]=i;return true;}
       }
    }
    return false;
 };
 U solo=0;
 for(int i=31;i>=0;--i){
    visited=0;
    if(!path(path,i))solo|=1u<<i;
    if(popcount(free)<6)return 0;
 }
 assert(popcount(free)==6);
 U forbidden=0;
 for(U b=solo;b;b&=b-1)forbidden|=adj[countr_zero(b)];
 // Select a set of matched odd vertices. All unmatched sites are compulsory.
 // Odd sites not taken oblige us to take their respective even partners.
 auto count=[&](auto &&self,U todo,U odds,U excluded)->int{
     if(odds&excluded)return 0;
     if(!todo)return 1;
     int j=countr_zero(todo);
     for(U s=todo;s;s&=s-1){
        int k=countr_zero(s);
        if((excluded>>k&1)||(odds&adj[prev[k]])){j=k;break;}
     }
     U x=1u<<j;
     return self(self,todo^x,odds|x,excluded)+self(self,todo^x,odds,excluded|adj[prev[j]]);
 };
 return count(count,~free,free,forbidden);
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 auto hi=load(25),lo=load(26),lo2=load(26),hi2=load(25);
 for(int k=0;k<2;++k){
   W n=0,c=0,v=0;
   map<P,W>counts;
   for(auto h:(k?hi2:hi)){
      P f{0,1,2,3,4,5};
      do{
        G reps[64];for(U t=0;t<64;++t)reps[t]=relabel(h.g,f,t);
        for(auto &l:(k?lo2:lo))for(auto &z:reps){
          G g;for(int d=0;d<6;d++)g[d]=z[d]&l.g[d];
          n++;
          if(bad<1,4,0,5,2,3>(g)||bad<3,2,5,0,4,1>(g)||
             bad<0,5,4,3,2,1>(g)||bad<5,1,2,4,3,0>(g))continue;
          c++;
          if(int a=solve(g)){
             v++;
             P q;for(int d=0;d<6;d++)q[d]=popcount(z[d])+popcount(l.g[d]);
             sort(q.begin(),q.end());
             counts[q]+=a*l.n*h.n;
          }
        }
      }while(next_permutation(f.begin(),f.end()-1));
   }
   cerr<<k<<" "<<n<<" "<<c<<" "<<v<<endl;
   for(auto [q,m]:counts){
      cout<<104-k;for(int i=0;i<5;++i)cout<<" "<<q[i];cout<<" "<<m<<endl;
   }
 }
}
