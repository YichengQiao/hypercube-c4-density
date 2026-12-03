#include "../../phase80/broad/geometry.hpp"
const int N=15;
bool shortcut(array<int,15>w){
 int d[256]={};bool sw[2048]={};
 for(int i=0;i<N;i++){
  int e=w[i];sw[e]=1;d[e/8]++;d[(e/8)^(1<<(e%8))]++;
 }
 vector<int> v;for(int i=0;i<256;i++)if(d[i]>=2)v.push_back(i);
 auto fee=[&](int x,int y){
  int z=x^y;
  if(popcount((unsigned)z)!=1)return 0;
  return 2*int(sw[8*min(x,y)+countr_zero(unsigned(z))])-1;
 };
 int n=v.size();
 for(int a=0;a<n;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++){
  int x=v[a],y=v[b],z=v[c];
  int f=12-d[x]-d[y]-d[z]+fee(x,y)+fee(z,y)+fee(x,z);
  if(f<0)return true;
  for(int i=0;i<c;i++)if(f+4-d[v[i]]+fee(v[i],x)+fee(v[i],y)+fee(v[i],z)<0)return true;
 }
 return false;
}

int pc(int x){return popcount(unsigned(x));}
int bit(int x){return countr_zero(unsigned(x));}
struct State{
  unsigned char count[16384]={},degree[256]={},sw[2048]={};
  int c=0,tri=0;
  void set(int e){
    int a=sw[e]?-1:1;sw[e]^=1;degree[e/8]+=a;degree[endv(e)]+=a;
    for(int f:squares[e]){
      int n=count[f],m=n+a;
      c+=m/2-n/2;tri+=(m==3)-(n==3);count[f]=m;
    }
  }
  int loss(int e)const{
    int n=0;for(int f:squares[e])n+=!(count[f]&1);
    return n;
  }
  // Enumerate connected cuts of size <= 5, rooted at their least vertex.
  // Class 1 means a strict shortcut. 2 means an equal cut exposing lower loss.
  int tied(){
    vector<int> v;int adj[30]={},on[30]={},bad[30]={},extra[30]={},id[256];
    fill_n(id,256,-1);
    for(int x=0;x<256;x++)if(degree[x]){
      id[x]=v.size();v.push_back(x);
    }
    for(int a=0;a<int(v.size());a++)for(int j=0;j<8;j++){
      int x=v[a],y=x^(1<<j),e=edge(x,j);
      bool fail=!sw[e]&&loss(e)<3;
      if(id[y]<0){extra[a]|=fail;continue;}
      int m=1<<id[y];adj[a]|=m;
      if(sw[e])on[a]|=m;
      if(fail)bad[a]|=m;
    }
    auto go=[&](auto&&self,int m,int fr,int excl,int val,int n)->int{
      if(val<0)return 1;
      if(!val){
        for(int t=m;t;t&=t-1){
          int i=bit(t);
          if(extra[i]||(bad[i]&~m))return 2;
        }
      }
      if(n==5)return 0;
      while(fr){
        int u=fr&-fr,i=bit(u);
        fr-=u;excl|=u;
        int z=self(self,m|u,fr|(adj[i]&~excl),excl,
            val+4-degree[v[i]]-pc(adj[i]&m)+2*pc(on[i]&m),n+1);
        if(z)return z;
      }
      return 0;
    };
    for(int i=0;i<int(v.size());i++){
      int excl=(2<<i)-1;
      if(int z=go(go,1<<i,adj[i]&~excl,excl,4-degree[v[i]],1))return z;
    }
    return 0;
  }
};
State st;
// Decide a cheap superset of the possible remaining completions. If an
// old edge has reached its lowest permitted loss, every candidate for the
// following insertion is among its 21 cofacial neighbours.
bool viable(Shape &s, const int *lo,const int *hi) {
  int i=s.size()+1;
  if(i>15)return true;
  int need=max({0,i-12,lo[i]-st.c});
  int root=-1;
  for(int e:s){
    int x=st.loss(e);
    if(x+1<need)return false;
    if(x<need)root=e;
  }
  if(root<0)return true;
  for(int z:neighbors[root]){
    if(st.sw[z]||st.degree[z/8]>=4||st.degree[endv(z)]>=4)continue;
    int a=7-st.loss(z);
    if(a<need||st.c+a>hi[i])continue;
    st.set(z);bool ok=2*(st.c-st.tri)>=i*a;
    if(ok)for(int e:s)if(st.loss(e)<a){ok=false;break;}
    if(ok){s.push_back(z);ok=viable(s,lo,hi);s.pop_back();}
    st.set(z);
    if(ok)return true;
  }
  return false;
}
int main(int argc,char**argv){
  geometry();int lo[16]={},hi[16]={};
  lo[15]=hi[15]=26;lo[14]=hi[14]=23;lo[13]=20;hi[13]=21;
  lo[12]=18;hi[12]=20;lo[11]=16;
  for(int i=11;i>=2;i--)lo[i-1]=lo[i]-2*lo[i]/i;
  for(int i=2;i<=11;i++)hi[i]=20;
  Shapes layer{{0}};
  int mod=atoi(argv[1]),res=atoi(argv[2]);assert(mod>=100&&res<mod);
  for(int i=2;i<=15;i++){
    Shapes next;long chosen=0,forced=0,hits=0;
    for(auto&s:layer){
      if(i==9){
        unsigned h=1;for(int e:s)h=(h^(h>>7)^unsigned(e))*2654435761u;
        if((h^(h>>16))%mod!=unsigned(res))continue;
      }
      chosen++;
      int used=0;for(int e:s){st.set(e);used|=endv(e);}
      int k=pc(used);assert(used==(1<<k)-1);
      int need=max({0,i-12,lo[i]-st.c});
      int pivot=-1;
      for(int e:s)if(st.loss(e)<need){pivot=e;break;}
      if(pivot>=0)forced++;
      // Loss increases by one iff the new edge shares an odd-count square.
      auto&pool=pivot<0?all_edges:neighbors[pivot];
      for(int z:pool){
        int x=z/8,y=endv(z),o=x>>k;
        if((o&(o+1))||(z%8>=k&&z%8!=k+pc(o)))continue;
        if(st.sw[z]||st.degree[x]==4||st.degree[y]==4)continue;
        int a=7-st.loss(z),c=st.c+a;
        if(a<need||c>hi[i]||a*i>2*c)continue;
        bool skip=false;
        for(int v:{x,y})if(st.degree[v]==3)for(int j=0;j<8;j++)
          if(st.degree[v^(1<<j)]==4&&!st.sw[edge(v,j)])skip=true;
        if(skip)continue;
        st.set(z);
        int floor=max(a, i==15?3:lo[i+1]-c-1);
        if(a<floor||2*(c-st.tri)<i*floor)skip=true;
        for(int e:s)if(st.loss(e)<floor){skip=true;break;}
        if(!skip && i==15){
          array<int,15> W;copy(s.begin(),s.end(),W.begin());W[14]=z;
          int cnt[8]={},cross[8]={};
          for(int e:W){
            cnt[e%8]++;
            for(int f:squares[e])if((st.count[f]&1)){
              int price=3/st.count[f];
              cross[f/256/8]+=price;cross[f/256%8]+=price;
            }
          }
          skip=*max_element(cnt,cnt+8)>9||*min_element(cross,cross+8)<15||shortcut(W);
        }
        if(!skip){Shape t=s;t.push_back(z);
          if(argc<4||i<10||viable(t,lo,hi)){next.insert(canonical(t));hits++;}}
        st.set(z);
      }
      for(int e:s)st.set(e);
    }
    layer.swap(next);
    cerr<<i<<' '<<chosen<<' '<<forced<<' '<<hits<<' '<<layer.size()<<'\n';
  }
  long verdict[3]={};
  for(auto&s:layer){
    for(int e:s)st.set(e);
    int z=st.tied();verdict[z]++;
    cout<<z<<" ";for(int e:s)cout<<e<<" ";cout<<"\n";
    for(int e:s)st.set(e);
  }
  cerr<<verdict[0]<<" "<<verdict[1]<<" "<<verdict[2]<<"\n";
}
