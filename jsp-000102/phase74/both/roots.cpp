using W=uint64_t;
set<Q>valid;
Q count(G g){Q a;for(int i=0;i<5;i++)a[i]=popcount(g[i]);return a;}
struct Root {
  int id;G g;A adj;
  array<W,6> z;
  Root(int i,G s,A a):id(i),g(s),adj(a),z{}{
    for(int d=0;d<6;d++)for(U k=g[d];k;k&=k-1)z[d]|=1ull<<vertex(countr_zero(k),d);
  }
};
template<int ...I>
int greedy(const Root&x,const Root&y){
 W f=~0ull;
 auto step=[&](int i){
    W a=x.z[i]&y.z[i]&f&(f>>(1<<i));
    f^=a|(a<<(1<<i));
 };
 (step(I),...);return 32-popcount(f)/2;
}
int main(int argc,char**argv){
 assert(argc==5);
 int u=atoi(argv[1]),v=atoi(argv[2]),st=atoi(argv[3]),stop=atoi(argv[4]);
 const int cut=27+u+v;
 array<int,6>p{0,1,2,3,4,5};vector<Move>actions;
 do{for(int t=0;t<64;t++)actions.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()-1));
 // Always fix the lower prism. Do not quotient its stabilizer.
 int n;cin>>n;map<Q,vector<Root>> lows;
 for(int i=0;i<n;i++){
   G s;for(auto&x:s)cin>>x;int vol;cin>>vol;
   array<int,6>p{0,1,2,3,4,5};int j=0;while(popcount(s[j])!=26)j++;
   swap(p[j],p[5]);s=Move(p,0).apply(s);
   lows[count(s)].push_back({i,s,graph(s)});
 }
 Seeds high;high.get(25,actions);
 cin>>n;while(n--){
   Q q;for(auto&i:q)cin>>i;
   for(int i=0;i<(u?5:1);i++)for(int j=0;j<(v?5:1);j++){
     Q a=q;a[i]+=u;a[j]+=v;sort(a.begin(),a.end());valid.insert(a);
   }
 }
 stop=min(stop,int(high.data.size()));
 assert(0<=st&&st<stop);
 ios::sync_with_stdio(false);cin.tie(nullptr);
 for(int j=st;j<stop;j++){
    map<Q,vector<Root>> highs;set<G>seen;
    for(int k=0;k<int(actions.size());k++){
       G y=actions[k].apply(high.data[j]);
       if(high.stab[j].size()>1&&!seen.insert(y).second)continue;
       highs[count(y)].push_back({k,y,graph(y)});
    }
    long ranks[32]={};
    for(auto&[x,bs]:lows)for(auto&[y,ts]:highs){
      Q s;for(int k=0;k<5;k++)s[k]=x[k]+y[k];
      sort(s.begin(),s.end());if(!valid.contains(s))continue;
      for(auto&b:bs)for(auto&t:ts){
        if(greedy<5,0,1,2,3,4>(b,t)>cut||greedy<5,4,3,2,1,0>(b,t)>cut||
          greedy<0,1,2,3,4,5>(b,t)>cut||greedy<4,3,2,1,0,5>(b,t)>cut){ranks[cut+1]++;continue;}
        int n=rank27(b.adj,t.adj,cut);ranks[n]++;
        if(n<=cut){
           assert(n>=25);
           Row r{uint16_t(b.id),uint16_t(j),uint16_t(t.id),uint16_t(n)};
           cout.write((char*)r.data(),8);
        }
      }
    }
    cerr<<j;for(int k=25;k<=cut+1;k++)cerr<<" "<<ranks[k];cerr<<" "<<clock()/double(CLOCKS_PER_SEC)<<endl;
 }
}
