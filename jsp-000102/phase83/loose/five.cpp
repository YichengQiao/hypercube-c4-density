// Addable slots. Direction five in each prism is the distinguished axis.
G needs(G g){
 G need{};
 for(int d=0;d<6;d++)for(U w=~g[d];w;w&=w-1){
  int x=vertex(countr_zero(w),d),y=x^(1<<d);bool ok=true;
  for(int k=0;k<6;k++)if(d!=k&&(g[k]>>slot(x,k)&g[k]>>slot(y,k)&g[d]>>slot(x^(1<<k),d)&1))ok=false;
  if(ok)need[d]|=w&-w;
 }
 return need;
}
struct P:Root{
 G must;
 int flags=0;
 P(G g):Root(0,g,graph(g)),must(needs(g)){
   int h=32-popcount(g[5]);assert(h>=5&&h<=8);
   for(int d=0;d<5;d++){
       int n=0;for(int k=0;k<32;k++)n+=((~g[5])>>k)&(k>>d)&1;
       if(min(h-n,n)>=2&&max(h-n,n)<=4)flags|=1<<d;
   }
 }
};
long tested=0,ok=0,mustok=0,greedyok=0,nums[27]{};
void emit(const P &a,const P&b,Q spec,W points){
 array<int,6>order{0,1,2,3,4,5},p;
 stable_sort(order.begin(),order.begin()+5,[&](int i,int j){return spec[i]<spec[j];});
 for(int i=0;i<6;i++)p[order[i]]=i;Move m(p,0);
 G lo=m.apply(a.g),hi=m.apply(b.g);
 if(popcount(lo[5])<popcount(hi[5]))swap(lo,hi);
 W z=0;
 for(;points;points&=points-1)z|=1ull<<m.point[countr_zero(points)];
 W h=unsigned(~lo[5])|(W(unsigned(~hi[5]))<<32);
 cout.write((char*)&h,8);
 for(int s=0;s<2;s++){
   G a;for(int i=0;i<5;i++)a[i]=(lo[i]>>(16*s)&65535u)|((hi[i]>>(16*s))<<16);
   a[5]=z>>(32*s);cout.write((char*)&a,24);
 }
}
void compare(const P&a,const P&b,Q q,int k){
 tested++;if((k&~(a.flags&b.flags))!=0)return;
 ok++;for(int i=0;i<6;i++)if((a.must[i]&~b.g[i])||(b.must[i]&~a.g[i]))return;
 mustok++;
 if(greedy<5,0,1,2,3,4>(a,b)>26 || greedy<4,3,2,1,0,5>(a,b)>26 ||
    greedy<2,3,0,5,4,1>(a,b)>26 || greedy<1,0,4,2,5,3>(a,b)>26)return;
 greedyok++;A x;for(int i=0;i<32;i++)x[i]=a.adj[i]&b.adj[i];
 W need=0;
 for(int i=0;i<6;i++)for(U w=a.must[i]|b.must[i];w;w&=w-1){
   int u=vertex(countr_zero(w),i);
   need|=(1ull<<perm(u))|(1ull<<perm(u^(1<<i)));
 }
 auto [size,sites]=compute(x,need,26);
 if(size>26)return;nums[size]++;emit(a,b,q,physical(sites));
}
int main(int ac,char**av){
 ios::sync_with_stdio(false);cin.tie(0);
 Q target;for(int &v:target)cin>>v;
 int ns;cin>>ns;set<Q> allowed;for(int i=0;i<ns;i++){Q q;for(auto&v:q)cin>>v;allowed.insert(q);}
 ifstream f(av[1],ios::binary);int period=atoi(av[2]);assert(period>0);
 map<Q,vector<P>>lo;G g;int v,num=0;
 while(f.read((char*)&g,24)){
   f.read((char*)&v,4);assert(f.good());Q x=count(g),q=x;sort(q.begin(),q.end());
   if(!allowed.count(q))continue;
   if(num++%period==0)lo[x].emplace_back(g);
 }
 assert(f.eof());int nr;cin>>nr;
 array<int,6>perm{0,1,2,3,4,5};vector<Move>acts;
 do{for(int x=0;x<64;x++)acts.emplace_back(perm,x);}while(next_permutation(perm.begin(),perm.end()-1));
 set<G>known;long roots=0;
 for(int i=0;i<nr;i++){
   G t;for(U&x:t)cin>>x;assert(cin);map<Q,vector<P>>hi;
   for(int h=0;h<6;h++)if(popcount(t[h])==atoi(av[3])){
       swap(perm[5],perm[h]);G u=Move(perm,0).apply(t);swap(perm[5],perm[h]);
       set<G>images;for(auto&m:acts)images.insert(m.apply(u));
       if(!known.insert(*images.begin()).second)continue;
       roots++;for(auto&g:images)hi[count(g)].emplace_back(g);
   }
   for(auto&[x,a]:lo)for(auto&[y,b]:hi){
     Q q;int k=0;
     for(int i=0;i<5;i++){q[i]=x[i]+y[i];if(q[i]==40)k|=1<<i;}
     Q r=q;sort(r.begin(),r.end());if(r!=target)continue;
     for(int j=0;j<int(b.size());j+=64)
       for(auto &l:a)for(int m=j;m<min(int(b.size()),j+64);m++)compare(l,b[m],q,k);
   }
 }
 cerr<<num<<" "<<roots<<" "<<tested<<" "<<ok<<" "<<mustok<<" "<<greedyok;
 for(long x:nums)cerr<<" "<<x;cerr<<endl;
}
