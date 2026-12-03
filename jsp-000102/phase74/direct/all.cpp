#define main previous
#include "../../phase73/odd58/emit.cpp"
#undef main
G raw(G g){
  G w{};
  for(int i=0;i<6;i++)for(U v=g[i];v;v&=v-1){
     int k=countr_zero(v),x=k|((1^(popcount(U(k))&1))<<5);
     w[i]|=1u<<((x% (1<<i))|((x>>(i+1))<<i));
  }
  return w;
}
using Label=pair<U,V>;
Label label(G g){return {~g[5],spectrum(g)};}
int main(int argc,char**argv){
 int step=atoi(argv[1]);V id={0,1,2,3,4,5},p=id; vector<Move>act;
 do{for(int t=0;t<64;t++)act.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()-1));
 vector<G>deck[2];map<Label,L>groups;int stabilizer[421]={};
 long mass[2]={};
 for(int h=0;h<2;h++){
    int n;cin>>n;assert(n==(h?482:421));
    for(int i=0;i<n;i++){
      int vol;G a;for(U&u:a)cin>>u;cin>>vol;assert(cin);
      auto spec=spectrum(a);int k=find(spec.begin(),spec.end(),26-h)-spec.begin();
      assert(k<6&&vol%6==0);
      p=id;swap(p[k],p[5]);a=raw(Move(p,0).push(a));
      vector<G>orb;for(auto&o:act)orb.push_back(o.push(a));
      sort(orb.begin(),orb.end());orb.erase(unique(orb.begin(),orb.end()),orb.end());
      assert(orb.size()*6==vol);mass[h]+=orb.size();
      if(h){deck[h].insert(deck[h].end(),orb.begin(),orb.end());continue;}
      G u=*min_element(orb.begin(),orb.end(),[](G x,G y){return label(x)<label(y);});
      G s=raw(u);
      int count=0;for(int j=0;j<7680;j++)if(act[j].push(s)==u)stabilizer[i]=j,count++;
      assert(7680==count*orb.size()&&count<=2);
      groups[label(u)].push_back({u,i});deck[0].push_back(u);
    }
 }
 assert(groups.size()==11&&mass[0]==3079680&&mass[1]==3686400);
 map<V,array<long,6>>stats;long fit=0,uniq=0,nb=0,candidates=0;
 ofstream dst(argv[2],ios::binary);assert(dst);
 for(auto [x,low]:groups){
   tree.clear();make(low,0,low.size());Pair run{low};
   vector<Block>b;
   for(int j=0;j<int(deck[1].size());j+=step){
       G high=deck[1][j];candidates+=low.size();run.high=high;run.fit.clear();run.walk(0);
       if(run.fit.empty())continue;
       V sum=spectrum(high);for(int i=0;i<5;i++)sum[i]+=x.second[i];sum[5]=37;
       auto&rec=stats[ordered(sum)];fit+=run.fit.size();b.clear();
       for(auto [w,t]:run.fit){
          int ix=low[t].ix;
          if(stabilizer[ix]){
             auto other=act[stabilizer[ix]].push(raw(high));
             if(other<high)continue;
             rec[2]+=(other==high);
          }
          if(!w)assert(popcount(Graph(joint(high,low[t].g)).exposed(~0ull))==12);
          rec[w!=0]++;uniq++;
          add(b,low[t].g,w,152,ix);
       }
       for(auto&r:b){
          rec[3+bool(r.keep)]++;rec[5]+=popcount(r.keep)==37;nb++;
          uint16_t n=r.members.size();
          dst.write((const char*)&high,24).write((const char*)&r.core,24).write((const char*)&r.keep,8);
          dst.write((const char*)&n,2).write((const char*)r.members.data(),2*n);
       }
   }
   cerr<<candidates<<" "<<fit<<" "<<uniq<<" "<<nb<<endl;
 }
 for(const auto &g:deck[0])dst.write((const char*)&g,24);
 cout<<candidates<<" "<<fit<<" "<<uniq<<" "<<nb<<"\n";
 for(auto [z,a]:stats){
    for(int k:z)cout<<k<<" ";for(long k:a)cout<<k<<" ";cout<<"\n";
 }
}
