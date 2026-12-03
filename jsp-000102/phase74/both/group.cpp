int size0(const G&x){int n=0;for(U a:x)n+=popcount(a);return n;}
struct Group{B s;int x,y;};
int main(int argc,char**argv){
 assert(argc==4);int d=atoi(argv[1]);assert(d>=0);
 int n;cin>>n;vector<Q>qs(n);for(Q&q:qs)for(auto&x:q)cin>>x;
 ifstream f(argv[2],ios::binary);assert(f);
 string dst=argv[3];ofstream fout(dst),mout(dst+"-map",ios::binary);
 vector<pair<int,short>> links(3743096,{-1,-1});int ng=0;
 vector<Bin>batch;
 vector<array<int,4>>stats(n);
 auto process=[&](){
    if(batch.empty())return;
    auto&b=batch[0];auto&s=stats[b.spec];s[0]++;
    vector<Group>pool;
    for(auto&v:batch){
       s[1]++;
       int x=size0(v.s[0]),y=size0(v.s[1]),slack=246-x-y;
       assert(slack>=0&&slack<=37);
       int reqx=x-max(0,d-slack),reqy=y-max(0,d-slack);
       int best=-1,score=-1;
       for(int k=int(pool.size())-1;k>=0;k--){
          auto&z=pool[k];int t=0;
          for(int j=0;j<6;j++)t+=popcount(z.s[0][j]&v.s[0][j]);
          if(t<max(z.x,reqx))continue;
          int u=0;for(int j=0;j<6;j++)u+=popcount(z.s[1][j]&v.s[1][j]);
          if(u<max(z.y,reqy))continue;
          if(t+u>score){best=k;score=t+u;}
       }
       if(best<0){best=pool.size();pool.push_back({v.s,reqx,reqy});}
       else{
          Group&z=pool[best];z.x=max(z.x,reqx);z.y=max(z.y,reqy);
          for(int j=0;j<2;j++)for(int k=0;k<6;k++)z.s[j][k]&=v.s[j][k];
       }
       assert(links[v.id].first<0);links[v.id]={ng+best,v.mv};
    }
    // Assert the promised membership and both individual sheet bounds.
    for(auto&v:batch){
       auto&z=pool[links[v.id].first-ng];
       int ell=246-size0(v.s[0])-size0(v.s[1]);
       for(int j=0;j<2;j++){
          for(int k=0;k<6;k++)assert(!(z.s[j][k]&~v.s[j][k]));
          assert(size0(v.s[j])-size0(z.s[j])<=max(0,d-ell));
       }
    }
    for(auto&g:pool){
       s[2]++;s[3]+=246-size0(g.s[0])-size0(g.s[1])>2*d;
       fout<<b.holes;for(auto&a:g.s)for(U w:a)fout<<" "<<w;
       for(int k:qs[b.spec])fout<<" "<<k;fout<<" 37\n";
    }
    ng+=pool.size();batch.clear();
 };
 Bin b;
 while(f.read((char*)&b,sizeof(b))){
    if(batch.size()&&(batch[0].holes!=b.holes||batch[0].spec!=b.spec))process();
    batch.push_back(b);
 }
 process();assert(f.eof()&&fout&&mout);
 for(auto [g,k]:links){
    assert(g>=0&&k>=0);mout.write((char*)&g,4);mout.write((char*)&k,2);
 }
 for(auto q:stats){for(int i:q)cout<<i<<" ";cout<<endl;}
}
