using B=array<G,2>;
struct Bin {
 W holes; B s; int id;uint16_t spec,mv;
 bool operator<(const Bin&b)const{return tie(spec,holes,s,id)<tie(b.spec,b.holes,b.s,b.id);}
};
static_assert(sizeof(Bin)==64);
unsigned move(unsigned a,const Move&m){
 unsigned b=0;
 for(;a;a&=a-1)b|=1u<<m.point[countr_zero(a)];
 return b;
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 array<int,6>p{0,1,2,3,4,5};vector<Move>acts;
 do{for(int j=0;j<32;j++)acts.emplace_back(p,j);}while(next_permutation(p.begin(),p.end()-1));
 int n;cin>>n;map<Q,int>qi;
 for(int i=0;i<n;i++){Q q;for(auto&z:q)cin>>z;qi[q]=i;}
 map<Q,vector<int>> qcache;
 map<pair<Q,unsigned>,vector<int>> opts;
 vector<Bin> all;all.reserve(3800000);
 for(int f=1;f<argc;f++){
  ifstream inp(argv[f]);assert(inp);
  W h;Q q;int m;B s;
  while(inp>>h){
    for(auto &y:s)for(auto&x:y)inp>>x;for(int&x:q)inp>>x;inp>>m;
    assert(inp&&m==37&&popcount(U(h))==6&&popcount(U(h>>32))==7);
    Q sorted=q;sort(sorted.begin(),sorted.end());int a=qi.at(sorted);
    auto&aopts=qcache[q];
    if(aopts.empty()){
       for(int j=0;j<3840;j+=32){
         bool ok=true;for(int i=0;i<5;i++)if(q[i]!=sorted[acts[j].p[i]])ok=false;
         if(ok)for(int k=0;k<32;k++)aopts.push_back(j+k);
       }
    }
    auto&use=opts[{q,U(h)}];
    if(use.empty()){
       U best=~0u;
       for(int idx:aopts){
          U b=move(U(h),acts[idx]);
          if(b<best){best=b;use.clear();}
          if(b==best)use.push_back(idx);
       }
    }
    Bin best{};best.holes=~0ull;best.spec=a;
    for(int idx:use){
       auto&t=acts[idx];
       W H=move(U(h),t)|(W(move(h>>32,t))<<32);
       if(H>best.holes)continue;
       B b={t.apply(s[0]),t.apply(s[1])};
       bool swapped=b[1]<b[0];if(swapped)swap(b[0],b[1]);
       int k=idx+idx/32*32+32*swapped;
       Bin v{H,b,int(all.size()),uint16_t(a),uint16_t(k)};
       if(v<best)best=v;
    }
    assert(best.holes!=~0ull);all.push_back(best);
  }
  assert(inp.eof());
 }
 sort(all.begin(),all.end());long groups=0,dups=0,mx=0;int start=0;
 for(int i=0;i<int(all.size());i++){
    if(!i||all[i].spec!=all[i-1].spec||all[i].holes!=all[i-1].holes)start=i,groups++;
    else dups+=all[i].s==all[i-1].s;
    mx=max(mx,long(i+1-start));
 }
 cerr<<all.size()<<" "<<dups<<" "<<groups<<" "<<mx<<endl;
 cout.write((char*)all.data(),all.size()*sizeof(Bin));
}
