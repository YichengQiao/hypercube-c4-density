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

int main(int argc,char**argv){
 int loss=atoi(argv[1]);geometry(); Shapes next;
 long n=0,total=0;
 Shape s(14);
 while(cin>>s[0]){
  for(int i=1;i<14;i++)cin>>s[i];n++;
  unsigned char odd[16384]={},degree[256]={};int c=0;
  for(int e:s){degree[e/8]++;degree[endv(e)]++;for(int f:squares[e]){c+=odd[f];odd[f]^=1;}}
  if(c+loss!=26)continue;
  array<int,15> W;copy(s.begin(),s.end(),W.begin()); W[14]=-1;
  set<int> additions;for(int e:s)for(int z:neighbors[e])additions.insert(z);
  for(int z:additions){
    if(binary_search(s.begin(),s.end(),z)||degree[z/8]>=4||degree[endv(z)]>=4)continue;
    int a=0;for(int f:squares[z])a+=odd[f];
    if(a!=loss)continue;
    bool skip=false;
    for(int v:{z/8,endv(z)})if(degree[v]==3)for(int j=0;j<8;j++)if(degree[v^(1<<j)]==4&&!binary_search(s.begin(),s.end(),edge(v,j)))skip=true;
    if(skip)continue;
    W[14]=z; if(shortcut(W))continue;
    for(int f:squares[z])odd[f]^=1;
    int count[8]={};
    for(int e:W){
     int b=7;for(int f:squares[e])b-=odd[f];
     if(b<a)skip=true;
     count[e%8]++;
    }
    for(int f:squares[z])odd[f]^=1;
    if(skip||*max_element(count,count+8)>9)continue;
    int v[8];for(int i=0;i<8;i++)v[i]=15+6*count[i];
    unsigned char parity[16384]={};
    for(int e:W)for(int f:squares[e]){
     if(parity[f]){v[f/256/8]-=2;v[f/256%8]-=2;}
     parity[f]^=1;
    }
    if(*min_element(v,v+8)<5)continue;
    total++;
    next.insert(canonical(Shape(W.begin(),W.end())));
  }
 }
 cerr<<n<<" "<<total<<" "<<next.size()<<endl;
 for(auto &a:next){for(int e:a)cout<<e<<" ";cout<<"\n";}
}
