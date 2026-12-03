#include <unordered_map>
struct Info{array<int,14>w;vector<int>allowed;};
unordered_map<string,int> indexOf; vector<Info> pool;
long long allPlacements=0, degreeFits=0;
void append(string key,int *mv,int m,const int*w){
  int A[14]; unsigned char occ[16384]={},deg[256]={};vector<int> picks;
  for(int i=0;i<14;i++){
    int k=countr_zero(unsigned(mv[1<<(w[i]%8)]));
    A[i]=edge(mv[(w[i]/8)^m],k);deg[A[i]/8]++;deg[endv(A[i])]++;
    for(int f:squares[A[i]])occ[f]++;
  }
  for(int e:A)for(int j=0;j<7;j++)if(occ[squares[e][j]]==2)
     for(int k=0;k<3;k++)picks.push_back(neighbors[e][3*j+k]);
  sort(picks.begin(),picks.end());picks.erase(unique(picks.begin(),picks.end()),picks.end());
  vector<int> live;
  for(int e:picks){
    if(find(A,A+14,e)!=A+14)continue;
    bool ok=true;for(int f:squares[e])if(occ[f]%2)ok=false;
    if(!ok)continue;
    allPlacements++;
    if(deg[e/8]==4||deg[endv(e)]==4)continue;
    degreeFits++; live.push_back(e);
  }
  auto [it,fresh]=indexOf.emplace(key,pool.size());
  if(fresh){pool.push_back({});copy(A,A+14,pool.back().w.begin());pool.back().allowed.swap(live);}
  else{
    vector<int>out;auto&a=pool[it->second].allowed;
    set_intersection(a.begin(),a.end(),live.begin(),live.end(),back_inserter(out));a.swap(out);
  }
}
void output(){
  unsigned count=0,n=0;
  for(auto &t:pool)if(!t.allowed.empty()){
     count++;n+=t.allowed.size();
     for(int e:t.w)cout<<e<<" ";for(int e:t.allowed)cout<<e<<" ";cout<<"\n";
  }
  cerr<<allPlacements<<" "<<degreeFits<<" "<<pool.size()<<" "<<count<<" "<<n<<endl;
}
