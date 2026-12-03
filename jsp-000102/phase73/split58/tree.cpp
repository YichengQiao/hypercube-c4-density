#define main original
#include "../z37/core.cpp"
#undef main
using Group=vector<pair<G,int>>;
map<int,array<long,3>> checked;
ofstream rows;
long scans=0;
void walk(const Group&group,const vector<G>&domain,int minimum){
   if(domain.empty())return;
   G keep=group.front().first;std::array<std::array<int,32>,6> n={};
   for(auto [g,k]:group){
      keep=joint(keep,g);
      for(int i=0;i<6;i++)for(U z=g[i];z;z&=z-1)n[i][countr_zero(z)]++;
   }
   bool leaf=group.size()==1;
   int size=0;for(auto x:keep)size+=popcount(x);
   vector<G> next;
   bool shrink=size>=95;
   if(shrink){
    for(G g:domain){
       int m=matching(keep,g,27);++scans;
       if(m>27)continue;
       if(!leaf){next.push_back(g);continue;}
       int ix=group.front().second;
       checked[ix][0]++;checked[ix][1]+=m<27;
       Runner r(keep,g);r.minimum=minimum;if(rows.is_open())r.out=&rows;
       r.dfs(~0ull,0);assert(r.emit>0);checked[ix][2]+=r.emit;
    }
   }
   if(leaf){assert(shrink);return;}
   int d=-1,b=-1,v=0;
   for(int i=0;i<6;i++)for(int k=0;k<32;k++){
      int u=min(n[i][k],int(group.size())-n[i][k]);
      if(u>v)v=u,d=i,b=k;
   }
   assert(v>0);Group l,r;
   for(auto a:group)(((a.first[d]>>b)&1)?r:l).push_back(a);
   walk(l,shrink?next:domain,minimum);
   walk(r,shrink?next:domain,minimum);
}
int main(int argc,char**argv){
 Data db(argv[1]);int n;cin>>n;set<V>ok;
 for(int j=0;j<n;j++){V u;for(auto&x:u)cin>>x;ok.insert(u);}
 if(argc>3)rows.open(argv[3]);
 int ix;map<pair<V,U>,Group> all;
 while(cin>>ix){
   G raw;for(U&u:raw)cin>>u;
   G g=base.push(raw);assert((ordered(spectrum(g))==V{19,20,20,21,21,27}));
   checked[ix];all[{spectrum(g),g[5]}].push_back({g,ix});
 }
 for(auto&[key,L]:all){
    vector<G> dom;
    for(auto [v,idx]:db.spec){
      if(v[5]!=24)continue;
      V a=key.first;for(int i=0;i<5;i++)a[i]+=v[i];a[5]=37;
      if(!ok.contains(ordered(a)))continue;
      dom.insert(dom.end(),db.b.begin()+idx.first,db.b.begin()+idx.second);
    }
    assert(dom.size()==94080);walk(L,dom,atoi(argv[2]));
    cerr<<L.size()<<" "<<scans<<"\n";
 }
 for(auto [k,v]:checked)cout<<k<<" 94080 "<<v[0]<<" "<<v[1]<<" "<<v[2]<<"\n";
}
