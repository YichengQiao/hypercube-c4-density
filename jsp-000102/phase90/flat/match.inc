int main(int ac,char**av){
 geometry(); leftsize=atoi(av[1]);weight=atoi(av[2]);int n=atoi(av[3]),m=15-n;
 for(int e:all_edges)if(endv(e)<128)E.push_back(e);
 Axis p{0,1,2,3,4,5,6};
 for(int e:E){
    auto q=p;swap(q[0],q[e%8]);
    auto r=move(q,0);
    for(int f:E)root[e][f]=r[edge((f/8)^(e/8),f%8)];
    assert(!root[e][e]);
 }
 vector<Perm>acts;
 do{for(int i:{0,1})acts.push_back(move(p,i));}
 while(next_permutation(p.begin()+1,p.end()));
 map<V,vector<Ar>> index;
 Ar v{}; ifstream file(av[4]);assert(file);
 long size=0;
 while(file>>v[0]){
   for(int i=1;i<n;i++)file>>v[i];
   Part a=readPart(v,n);
   if(pc(a.forced)>1)continue;
   vector<Ar>cand;
   for(int i=0;i<n;i++)if(!a.forced||a.forced==(1<<i)){
      for(auto &t:acts){
        Ar b{};for(int j=0;j<n;j++)b[j]=t[root[v[i]][v[j]]];
        sort(b.begin(),b.begin()+n);assert(!b[0]);cand.push_back(b);
      }
   }
   sort(cand.begin(),cand.end());cand.erase(unique(cand.begin(),cand.end()),cand.end());
   for(auto&b:cand)index[readPart(b,n).sums].push_back(b);
   size+=cand.size();
 }
 long tested=0;
 int w[15],used[1024]={},clock=0;
 while(cin>>v[0]){
   for(int i=1;i<m;i++)cin>>v[i];
   Part b=readPart(v,m);
   if(pc(b.forced)>1)continue;
   for(int i=0;i<m;i++)if(!b.forced||b.forced==(1<<i)){
      auto &t=root[v[i]];V raw=115*ones-2;
      ++clock;
      for(int k=0;k<m;k++){
         int a=t[v[k]];used[a]=clock;w[k]=a+(m>7?1024:0);
      }
      for(int j=0;j<7;j++)raw+=((b.sums>>(8*j))&255)*unit(t[j]%8);
      for(auto &[fee,maps]:index){
         if(((raw+fee)&(128*ones))!=128*ones)continue;
         for(const auto&a:maps){
            tested++;int hit=0;
            for(int k=0;k<n;k++){
              int e=a[k];hit+=used[e]==clock;w[m+k]=e+(n>7?1024:0);
            }
            if(hit==1)inspect(w);
         }
      }
   }
 }
 cerr<<size<<" "<<tested<<" "<<N<<" "<<G<<" "<<signatures.size()<<endl;
}
