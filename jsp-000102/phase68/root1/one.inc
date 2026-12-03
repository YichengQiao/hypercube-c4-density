// Rebuild both exact occupancy levels and propagate their directional projections.
L active_holes;
struct WordGroup {
 std::array<int,3> counts;
 std::vector<L> ws;
 L one=full, some=0;
};
using GroupList=std::vector<WordGroup>;
using TwoLevels=std::array<GroupList,2>;
std::unordered_map<L,TwoLevels> levels;
TwoLevels& exactLevels(Map&m){
 int h=m.hp.get(active_holes);int cap=m.cap[h];L key=(L(m.w)<<8)|h;
 auto [it,fresh]=levels.try_emplace(key);auto&res=it->second;if(!fresh)return res;
 Half&a=get(split(m.w,0)),&b=get(split(m.w,1));
 int present=255^h, forbidden=induced[present]|((int(m.w>>24)&present)<<12);
 for(int d=0;d<=1;d++){
  int target=cap-d;
  std::unordered_map<unsigned,unsigned> group;
  for(int i=a.max;i>=0&&i+b.max>=target;i--)for(int x:a.layers[i]){
   int j=target-i, allow=all^(x&forbidden);
   if(j<0||b.cap[allow]<j)continue;
   for(int y:b.layers[j])if(!(y&~allow)){
    L z=combine(x,y);std::array<int,3> c{};
    for(int t=0;t<3;t++)c[t]=popcount(unsigned((z>>(8*t))&255));
    unsigned code=c[0]+9*c[1]+81*c[2];
    auto [v,newg]=group.try_emplace(code,res[d].size());
    if(newg)res[d].push_back({c});
    auto&g=res[d][v->second];g.ws.push_back(z);g.one&=z;g.some|=z;
   }
  }
  assert(!res[d].empty());
 }
 return res;
}

struct BoundWord{L one,some;std::array<int,13> px;};
std::array<int,13> projections(int x,int y,int z){
 return {x,y,z,x+y,x+z,y+z,x-y,x-z,y-z,x+y+z,x+y-z,x-y+z,-x+y+z};
}
struct Range{std::array<int,13>lo,hi;Range(){lo.fill(999);hi.fill(-999);}};
struct Options{std::vector<BoundWord> ws;Range r;};
long long level_calls=0,contradictions=0;
bool nearRefine(Board&s,const std::array<unsigned char,20>&force){
 for(int l:order){
  auto& part=use[l];if(part.slack!=1)continue;
  level_calls++;
  std::array<std::array<Options,2>,8> groups;
  std::array<int,3> axis={};
  for(int i=0;i<8;i++){
   auto&m=*part.cells[i].m;auto&lev=exactLevels(m);
   L yes=gather(s.yes,m),no=gather(s.no,m);
   std::array<int,3> local={m.slot[0]/64,m.slot[8]/64,m.slot[16]/64};
   auto sorted=local;std::sort(sorted.begin(),sorted.end()); if(i)assert(sorted==axis);else axis=sorted;
   for(int t=0;t<3;t++)for(int b=0;b<8;b++)assert(m.slot[8*t+b]/64==local[t]);
   for(int d=0;d<=1;d++)if(!d||!(force[l]>>i&1)){
    auto&v=groups[i][d];
    for(auto&g:lev[d]){
     if((yes&~g.some)||(no&g.one))continue;
     L one=g.one,some=g.some;
     if((yes&~one)||(no&some)){
      one=full;some=0;
      for(L w:g.ws)if((w&yes)==yes&&!(w&no)){one&=w;some|=w;}
      if(!some)continue;
     }
     std::array<int,3> count{};
     for(int t=0;t<3;t++)count[std::find(axis.begin(),axis.end(),local[t])-axis.begin()]=g.counts[t];
     auto p=projections(count[0],count[1],count[2]);v.ws.push_back({one,some,p});
     for(int t=0;t<13;t++){v.r.lo[t]=std::min(v.r.lo[t],p[t]);v.r.hi[t]=std::max(v.r.hi[t],p[t]);}
    }
   }
  }
  auto g=[](int a){return a<3?43:39;};auto goal=projections(g(axis[0]),g(axis[1]),g(axis[2]));
  std::array<L,8> fixed{}, possible{};fixed.fill(full);
  bool found=false;
  for(int exc=0;exc<8;exc++){
   std::array<int,13> lo{},hi{};bool ok=true;
   for(int i=0;i<8;i++){auto&v=groups[i][i==exc];if(v.ws.empty()){ok=false;break;}
    for(int k=0;k<13;k++){lo[k]+=v.r.lo[k];hi[k]+=v.r.hi[k];}}
   if(!ok)continue;
   for(int k=0;k<13;k++)if(goal[k]<lo[k]||goal[k]>hi[k])ok=false;
   if(!ok)continue;
   std::array<L,8> a,b{};a.fill(full);
   for(int i=0;i<8;i++){auto&v=groups[i][i==exc];
    for(auto&w:v.ws){bool fits=true;
     for(int k=0;k<13;k++)if(goal[k]<lo[k]-v.r.lo[k]+w.px[k]||goal[k]>hi[k]-v.r.hi[k]+w.px[k]){fits=false;break;}
     if(fits){a[i]&=w.one;b[i]|=w.some;}
    }
    if(!b[i]){ok=false;break;}
   }
   if(ok){found=true;for(int i=0;i<8;i++){fixed[i]&=a[i];possible[i]|=b[i];}}
  }
  if(!found){contradictions++;return false;}
  for(int i=0;i<8;i++){auto&m=*part.cells[i].m;push(s.yes,fixed[i],m);push(s.no,full^possible[i],m);}
 }
 return true;
}
