using Opt=pair<M,G>; // D hole word, guaranteed doubled slots
map<pair<M,S>,Opt> memoCore;
vector<array<int,4>> squares;
Opt core(M holes,S d){
 auto &opt=memoCore[{holes,d}];if(opt.first)return opt;
 array<int,80>a;
 S slack{};
 for(int i=0;i<5;i++){
  slack[i]=-d[i];
  for(int j=0;j<16;j++)slack[i]+=a[16*i+j]=1+bool((holes|(holes>>(1<<i)))>>add(j,i)&1);
  if(slack[i]<0)return opt;
 }
 G u;u.fill(65535);bool ok=false;
 auto go=[&](auto&go,int start)->void{
  for(int t=start;t<80;t++){
   auto f=squares[t];if(a[f[0]]+a[f[1]]+a[f[2]]+a[f[3]]<=6)continue;
   for(int k:f)if(slack[k/16]&&a[k]){slack[k/16]--;a[k]--;go(go,t);slack[k/16]++;a[k]++;}
   return;
  }
  ok=true;
  for(int k=0;k<80;k++)if(a[k]-slack[k/16]<2)u[k/16]&=~(1<<(k%16));
 };
 go(go,0);
 if(ok)opt={holes,u};
 return opt;
}
map<S,set<Opt>> pre(int t,M w,S ds,const char *path){
 map<S,set<Opt>> out; ifstream fin(path);assert(fin);
 map<M,vector<int>> idx;
 for(int i=0;i<(int)maps.size();i++)idx[maps[i].inverse()(~w)].push_back(i);
 int j;Q holes;int z;
 while(fin>>j>>holes){
  S quota;for(auto &x:quota)fin>>x;fin>>z;
  for(int m:idx[M(holes>>32)]){
   Chart &u=maps[m];S e,f;
   for(int i=0;i<5;i++)e[i]=quota[i]-ds[u.p[i]],f[u.p[i]]=quota[i];
   auto [h,d]=core(M(holes),e);if(!h)continue;
   out[f].insert({u(h),u(d)});
  }
 }
 return out;
}
H6 multi(H6 a,H6 b){for(int i=0;i<6;i++)a[i]&=b[i];return a;}
void squareInit(){
 for(int i=0;i<5;i++)for(int j=0;j<i;j++)for(int x=0;x<32;x++)if(!(x&((1<<i)|(1<<j))))squares.push_back({16*i+del(x,i),16*j+del(x,j),16*i+del(x^(1<<j),i),16*j+del(x^(1<<i),j)});
 assert(squares.size()==80);
}
