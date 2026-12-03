#include<bits/stdc++.h>
using namespace std;
using Graph=array<uint8_t,256>;
mt19937 rng;
int die(int n){assert(n>0);return rng()%n;}
int wt(int v){return popcount(unsigned(v));}
bool bit(const Graph&g,int x,int b){return g[x]&b;}
void flip(Graph&g,int x,int b){g[x]^=b;g[x^b]^=b;}
int distance(const Graph&a,const Graph&b){
 int z=0;for(int i=0;i<256;i++)z+=wt(a[i]^b[i]);return z/2;
}
struct Stat{
 int e=0,D=0,Z=0,full=0,gap=0,best=-1,counts[8]{};
 Stat(const Graph&g){
   for(int x=0;x<256;x++)for(int i=0;i<8;i++)if(!(x>>i&1)){
     int b=1<<i;
     if(bit(g,x,b))counts[i]++,e++;
     for(int a=1;a<b;a*=2)if(!(x&a)){
        int k=int(bit(g,x,b))+bit(g,x,a)+bit(g,x^a,b)+bit(g,x^b,a);
        full+=k==4;Z+=k==0;D+=!(k&1);
     }
   }
   best=distance(counts,max_element(counts,counts+8));
   for(int i=0;i<8;i++)gap+=abs(counts[i]-(i==best?88:85));
 }
};
void save(const Graph& g,string name){
 ofstream f(name);
 for(int x=0;x<256;x++)for(int i=1;i<256;i*=2)if(!(x&i)&&bit(g,x,i))f<<x<<" "<<x+i<<"\n";
}
int optimize(Graph&g,int b,int forced){
 // Intersection graph indexed by endpoints on the b=0 side.
 // Remove all neighbours of a compulsory selected site.
 int link[256],s[256],seen[256]={},mask[256]={},deleted=0;
 fill(link,link+256,-1);fill(s,s+256,0);
 for(int x=0;x<256;x++)if(!(x&b))mask[x]=g[x]&g[x^b]&~b;
 if(forced>=0){
   for(int j=mask[forced];j;j&=j-1){
       int y=forced^(j&-j);
       s[y]=-1;deleted++;
       for(int h=mask[y];h;h&=h-1)mask[y^(h&-h)]^=h&-h;
       mask[y]=0;
   }
 }
 int tick=0,matched=0;
 auto augment=[&](auto&self,int x)->bool{
   for(int t=mask[x];t;t&=t-1){
      int y=x^(t&-t);
      if(seen[y]==tick)continue;seen[y]=tick;
      if(link[y]<0||self(self,link[y])){link[x]=y;link[y]=x;return true;}
   }
   return false;
 };
 for(int x=0;x<256;x++)if(!(x&b)&&wt(x)%2==0&&!s[x]){
   tick++;matched+=augment(augment,x);
 }
 // Picking a matched endpoint forces the opposite endpoint off.
 // Its other neighbours are also off, hence their mates are on.
 auto choose=[&](auto&self,int x)->void{
   if(s[x]==1)return;assert(!s[x]);s[x]=1;
   for(int t=mask[x];t;t&=t-1){
      int y=x^(t&-t);
      if(s[y]==-1)continue;
      assert(!s[y]&&link[y]>=0);s[y]=-1;self(self,link[y]);
   }
 };
 for(int x=0;x<256;x++)if(!(x&b)&&!s[x]&&link[x]<0)choose(choose,x);
 int offset=die(256),step=2*die(128)+1,total=0;
 for(int i=0;i<256;i++){
   int x=(i*step+offset)&255;if(x&b)continue;
   if(!s[x])choose(choose,die(2)?x:link[x]);
   if((s[x]==1)!=bit(g,x,b))flip(g,x,b);
   total+=s[x]==1;
 }
 assert(total==128-matched-deleted&&(forced<0||bit(g,forced,b)));
 return total;
}
bool star(Graph&g,int b,int v){
 // In the sheets, all new full squares would have to pass through v.
 int z=(255^b)&~g[v];
 for(int s=z;s;s&=s-1){
   int p=s&-s;
   for(int t=s^p;t;t&=t-1){
      int q=t&-t;if((g[v^p]&q)&&(g[v^q]&p))return false;
   }
 }
 for(int i=1;i<256;i*=2)if(i!=b)flip(g,v,i);
 return true;
}
int main(int argc,char**argv){
 assert(argc==4);int seeds;cin>>seeds;int episodes=atoi(argv[1]),steps=atoi(argv[2]);
 string out=argv[3];map<int,array<int,3>> highs,clips;
 for(int seed=0;seed<seeds;seed++){
   rng.seed(74681+seed);Graph base{};
   for(int j=0;j<682;j++){
      int x,y;cin>>x>>y;
      assert(cin&&x>=0&&y>x&&y<256&&wt(x^y)==1&&!bit(base,x,x^y));flip(base,x,x^y);
   }
   Stat initial(base);assert(!initial.full);
   array<int,5>tries{},accepted{};map<int,array<int,4>> levels;
   for(int round=0;round<episodes;round++){
     Graph g=base;Stat p=initial;
     for(int step=0;step<steps;step++){
       Graph h=g;
       int i=die(8),b=1<<i,v=die(256),roll=die(100);
       int k=roll<30?0:roll<65?1:roll<94?2:roll<97?3:4;
       tries[k]++;int forced=-1;
       if(k==1){while(g[v]&b)v=die(256);forced=v&~b;}
       if(k==2){
          for(int m=0;m<24&&wt(g[v]&~b)>4;m++)v=die(256);
          if(!star(h,b,v))continue;
       }
       if(k>=3){
          int shift=(1<<die(8))&~b;if(k==4)shift^=(1<<die(8))&~b;
          if(!shift)continue;
          for(int x=0;x<256;x++)if(x&b)h[x]=(g[x]&b)|(g[x^shift]&~b);
       }
       int r=optimize(h,b,forced);
       if(g==h)continue;
       int e=p.e-p.counts[i]+r+(k==2?7-2*wt(g[v]&~b):0);
       if(e<680)continue;
       Stat a(h);assert(a.e==e&&!a.full);int dist=distance(base,h);
       auto &s=levels[e];s[0]++;s[1]=max(s[1],dist);s[2]=max(s[2],a.D);s[3]=max(s[3],a.Z);
       if(e>=683){save(h,out+"/winner.edges");return 0;}
       array<int,3>key{a.D,-a.gap,dist},cap{-a.gap,a.D,dist};
       if(!highs.contains(e)||key>highs[e]){highs[e]=key;save(h,out+"/D"+to_string(e)+".edges");}
       if(!clips.contains(e)||cap>clips[e]){clips[e]=cap;save(h,out+"/A"+to_string(e)+".edges");}
       int f=(a.e-p.e)*(round%3==0?20:round%3==1?35:65)
             +a.D-p.D + (round%2?7:1)*(p.gap-a.gap);
       int temp=4+15*(steps-step)/steps;
       if(f>=0 || die(1000000)<int(1e6*exp(double(f)/temp))){
         g=h;p=a;accepted[k]++;
       }
     }
   }
   cout<<seed<<" try";for(int n:tries)cout<<" "<<n;
   cout<<" ok";for(int n:accepted)cout<<" "<<n;cout<<endl;
   for(auto [n,z]:levels){cout<<seed<<" "<<n;for(int j:z)cout<<" "<<j;cout<<endl;}
 }
}
