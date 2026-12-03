#define main widthmain
#include "width.cpp"
#undef main
int main(){
 for(int i=0;i<5;i++)for(int z=1;z<65536;z++)slot[i][z]=slot[i][z&(z-1)]|(1u<<add(__builtin_ctz(z),i));
 for(int n=0;n<445;n++){
    Row r;auto &[a,b,c,d,h,H,u,v]=r;
    for(auto k:{&a,&b,&c,&d})for(auto &t:*k)cin>>t;
    cin>>h>>H>>u>>v;far.push_back(r);
 }
 init();
 map<tuple<int,int,int>,int> hist;
 int nf=0;
 for(auto &[a,b,c,d,h,H,u,v]:far){
  if(85-N(u)-N(v)!=40)continue;
  S sum=spec(a)+spec(b)+spec(c)+spec(d);
  for(auto &n:sum)n=85-n;
  S ss=sum;sort(ss.begin(),ss.end());
  if(ss[4]+ss[3]+ss[2]+max(ss[1],40)>168)continue;
  nf++;
  for(auto q:{a,b})for(auto& [t,g,m]:extend(q)){
    hist[{n(q),t,n(g)}]++;
  }
 }
 cerr<<nf<<endl;
 for(auto &[r,k]:hist){auto [a,b,c]=r; cout<<a<<" "<<b<<" "<<c<<" "<<k<<endl;}
}
