#include "stars.hpp"
#include <map>
#include <tuple>
using U=uint32_t;
using Row=tuple<uint64_t,U,int,int,int>;
int main(int argc,char **argv){
  int l=atoi(argv[1]),r=atoi(argv[2]),lim=atoi(argv[3]);
  Join a(l,r,lim);auto anchor=a.a.reached[0];
  vector<U> sharing;for(int e:a.a.pool){
    U w=a.a.reached[e]&~anchor;
    if(popcount(w)>1)sharing.push_back(w);
  }
  set<Row> old={{0,0,0,0,0}},out;uint64_t seen=0;
  for(int i=0;i<4;i++){
    out.clear();uint64_t future=0;for(int j=i+1;j<4;j++)future|=a.on[j];
    map<uint64_t,set<Row>> rows;
    for(int m=0;m<128;m++)for(auto &t:a.lists[i][m])
      rows[seen&t.spin].emplace(t.spin&future,(U(m)<<(7*i))&~anchor,t.charge,t.budget0,t.budget1);
    for(auto [v,w,c,d,e]:old)for(auto [vv,ww,cc,dd,ee]:rows[v&a.on[i]]){
       if(c+cc>lim||d+dd>1||e+ee>1)continue;
       U candidate=w|ww;int lower=popcount(candidate);
       for(U f:sharing)lower-=max(0,popcount(f&candidate)-1);
       if(lower>6)continue;
       out.emplace((v|vv)&future,candidate,c+cc,d+dd,e+ee);
    }
    old.swap(out);seen|=a.on[i];
    cerr<<i<<" "<<old.size()<<endl;
  }
  set<U> words;
  for(auto [v,w,c,d,e]:old)words.insert(w);
  vector<array<int,28>> perms;
  array<int,8> p={0,1,2,3,4,5,6,7};
  do{
     auto role=[&](int i){return i<=l?0:i<=l+r?1:i<=4?2:3;};
     bool good=true;for(int i=1;i<8;i++)if(role(i)!=role(p[i]))good=false;
     if(!good)continue;
     array<int,28> b;
     for(int j=0;j<28;j++){
        int jj=p[j/7+1]-1, k=p[a.axis[j/7][j%7]];
        b[j]=7*jj+k-(k>a.a.plus[jj]%8);
     }
     perms.push_back(b);
  }while(next_permutation(p.begin()+1,p.end()));
  long long sizes[7]{};
  for(U w:words){
    bool good=true;
    for(auto &p:perms){U m=0;for(U q=w;q;q&=q-1)m|=1<<p[countr_zero(q)];if(m<w){good=false;break;}}
    if(!good)continue;
    int lower=popcount(w);for(U f:sharing)lower-=max(0,popcount(f&w)-1);
    sizes[max(0,lower)]++;cout<<w<<'\n';
  }
  for(auto x:sizes)cerr<<x<<" ";cerr<<"\n";
}
