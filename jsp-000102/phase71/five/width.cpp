#include "common.h"
using M=uint32_t;
using Q=uint64_t;
using H6=array<Q,6>;
using Row=tuple<G,G,G,G,M,M,M,M>;
vector<Row> far;
M slot[5][65536];
H6 six(G x,G y,M w){
 H6 u;
 for(int i=0;i<5;i++)u[i]=(Q(slot[i][y[i]])<<32)|slot[i][x[i]];
 u[5]=w;return u;
}
int augment(H6 a){
 Q nb[64]={};int mate[64];
 fill(mate,mate+64,-1);
 for(int i=0;i<6;i++)for(Q z=a[i];z;z&=z-1){
   int x=__builtin_ctzll(z),y=x+(1<<i);
   if(N(x)%2)swap(x,y);nb[x]|=1ull<<y;
 }
 Q seen;
 auto go=[&](auto&go,int x)->bool{
   while(nb[x]&~seen){
      int y=__builtin_ctzll(nb[x]&~seen);seen|=1ull<<y;
      if(mate[y]<0||go(go,mate[y])){mate[y]=x;return true;}
   }
   return false;
 };
 int ans=0;
 for(int x=0;x<64;x++){seen=0;ans+=go(go,x);}
 return ans;
}
int greedy(const H6 &a){
 Q used=0,m;
 #define DIR(k) m=a[k]&~(used|(used>>(1<<k)));used|=m|(m<<(1<<k))
 DIR(0);DIR(1);DIR(2);DIR(3);DIR(4);DIR(5);
 int c=__builtin_popcountll(used);used=0;
 DIR(4);DIR(3);DIR(2);DIR(1);DIR(0);DIR(5);
 return max(c,__builtin_popcountll(used))/2;
}
using List=vector<M>;
List sets(G x,G y,int k,M valid=~0u){
 List r;
 auto go=[&](auto&go,M take,M left,int free)->void{
    if(!free){r.push_back(take);return;}
    if(N(left)<free)return;
    int z=__builtin_ctz(left);
    M bit=1u<<z;
    go(go,take,left^bit,free);left^=bit;
    for(int i=0;i<5;i++)if((x[i]&y[i])>>del(z,i)&1)left&=~(1u<<(z^(1<<i)));
    go(go,take|bit,left,free-1);
 };
 go(go,0,valid,k);return r;
}
#include "core.hpp"
#include "joint.hpp"
map<Row,map<M,List>> both;
int main(int argc,char **argv){
 for(int i=0;i<5;i++)for(int z=1;z<65536;z++)slot[i][z]=slot[i][z&(z-1)]|(1u<<add(__builtin_ctz(z),i));
 for(int n=0;n<445;n++){
    Row r;auto &[a,b,c,d,h,H,u,v]=r;
    for(auto k:{&a,&b,&c,&d})for(auto &t:*k)cin>>t;
    cin>>h>>H>>u>>v;far.push_back(r);
 }
 squareInit();init();int target=atoi(argv[1]),stride=argc>3?atoi(argv[3]):1;
 long ca=0,cb=0;
 for(auto &F:far){
    auto &[a,b,c,d,h,H,u,v]=F;
    if(85-N(u)-N(v)!=target)continue;
    auto C=h?List{~h}:sets(c,d,24);
    auto& R=both[F];
    for(M w:C)for(auto z:sets(a,b,12,~(H&w)))R[z].push_back(w);
    ca+=R.size();for(auto &[p,s]:R)cb+=s.size();
 }
 cerr<<ca<<" "<<cb<<endl;
 int r=0;map<int,array<long,10>> hist;
 for(auto &[t,id,h,x,y,w]:roots){
   if(t<25+246-target-101||++r%stride) continue;
   auto &tot=hist[t];auto opts=pre(t,w,spec(x)+spec(y),argv[2]);
   vector<H6> views;
   for(auto &u:maps)for(int f=0;f<2;f++)views.push_back(six(u(f?y:x),u(f?x:y),u(w)));
   for(auto &[a,b,c,d,y,H,u,v]:far){
      int q=85-N(u)-N(v);if(q!=target)continue;
      int id=distance(far.begin(),find(far.begin(),far.end(),Row{a,b,c,d,y,H,u,v}));
      S sum=spec(a)+spec(b)+spec(c)+spec(d);
      for(auto &n:sum)n=85-n;
      auto ss=sum;sort(ss.begin(),ss.end());
      if(ss[4]+ss[3]+ss[2]+max(ss[1],q)>168)continue;
      H6 z=six(a,b,0); auto& all=both[Row{a,b,c,d,y,H,u,v}];
      for(int i=0;i<7680;i+=64){
        S k=sum;
        for(int j=0;j<5;j++)k[j]-=__builtin_popcountll(views[i][j]);
        if(*max_element(k.begin(),k.end())>21||accumulate(k.begin(),k.end(),0)-*min_element(k.begin(),k.end())>82)continue;
        for(int l=i;l<i+64;l++){
           tot[0]++;
           H6 shared;
           for(int k=0;k<6;k++)shared[k]=views[l][k]&z[k];
           if(greedy(shared)>24)continue;
           tot[1]++;
           if(augment(shared)>24)continue;
           tot[2]++;
           map<M,int> cheap;
           for(auto &[p,C]:all){
             shared[5]=views[l][5]&p;
             int co=augment(shared);if(co>24)continue;
             for(auto w:C)cheap[w]=max(cheap[w],43-co);
             tot[3]++;tot[4]+=C.size();
           }
           if(cheap.empty())continue;
           auto &pm=maps[l/2];S sp;for(int j=0;j<5;j++)sp[j]=sum[pm.p[j]];
           for(auto [h,g]:opts[sp]){
              G a=pm(g);M holes=pm(h);H6 D=six(a,a,~holes);
              H6 shore=multi(views[l],D);
              if(greedy(shore)>64-target||augment(shore)>64-target)continue;
              for(auto [v,k]:cheap){
                 H6 f=multi(six(c,d,v),D);
                 tot[5]++; if(greedy(f)>k)continue;tot[6]++;
                 if(augment(f)>k)continue;
                 tot[7]++;
                 S e=sum;for(int j=0;j<5;j++)e[j]-=__builtin_popcountll(views[l][j]);
                 Guard gd{views[l],six(c,d,v),e,64-target,k,holes};
                 gd.limit=argc>4?atoi(argv[4]):1;
                 int keep=gd.run(D);tot[8]+=keep;tot[9]+=gd.explored;
                 if(keep){
                    cout<<"board "<<id<<" ";
                    for(Q q:views[l])cout<<q<<" ";
                    cout<<v<<" "<<holes<<" "<<k;
                    for(int j:e)cout<<" "<<j;
                    cout<<endl;
                 }
              }
           }
        }
      }
   }
 }
 for(auto [t,v]:hist){cout<<t;for(auto q:v)cout<<" "<<q;cout<<endl;}
 return 0;
}
