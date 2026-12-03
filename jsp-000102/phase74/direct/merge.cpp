#define main previous
#include "../../phase73/odd58/emit.cpp"
#undef main
#define STEP 1
#include "../../phase73/near247/export.hpp"
#include "trees.hpp"
using Key=pair<W,V>;
using Word=array<U,12>;
struct Chart{
 W holes;V q,perm;int site[64],slot[6][32];
 Chart()=default;
 Chart(Key x){
    q=x.second;sort(q.begin(),q.end()-1);V p={0,1,2,3,4,5};holes=~0ull;
    do{
       bool ok=true;for(int i=0;i<6;i++) ok &= q[p[i]]==x.second[i];
       if(!ok)continue;
       int u[64]={};
       for(int k=1;k<64;k++)u[k]=u[k&(k-1)]|(1<<p[countr_zero(U(k))]);
       for(int t=0;t<32;t++){
          W h=0;for(W b=x.first;b;b&=b-1)h|=1ull<<(u[countr_zero(b)]^t);
          if(h>=holes)continue;
          holes=h;perm=p;for(int j=0;j<64;j++)site[j]=u[j]^t;
       }
    }while(next_permutation(p.begin(),p.end()-1));
    assert(holes!=~0ull);
    for(int i=0;i<6;i++)for(int u=0;u<32;u++){
       int k=site[odd(i,u)],d=perm[i];slot[i][u]=(k%(1<<d))|((k>>(d+1))<<d);
    }
 }
 Word apply(G*g){
    Word w{};
    for(int j=0;j<2;j++)for(int d=0;d<6;d++)for(U z=g[j][d];z;z&=z-1)w[6*j+perm[d]]|=1u<<slot[d][countr_zero(z)];
    if(lexicographical_compare(w.begin(),w.begin()+6,w.begin()+6,w.end()))swap_ranges(w.begin(),w.begin()+6,w.begin()+6);
    return w;
 }
};
int cost(Word v){int n=247;for(auto u:v)n-=popcount(u);return n;}
Word common(Word w,Word x){for(int i=0;i<12;i++)w[i]&=x[i];return w;}
struct Bag{Word w;long n;};
long outputs=0,weight=0;
vector<Bag> result;
using It=vector<Bag>::iterator;
void solve(It st,It ed,int bound){
    Word w=st->w;long count=0;
    for(It j=st;j<ed;j++){w=common(w,j->w);count+=j->n;}
    if(ed-st==1||cost(w)<=bound){result.push_back({w,count});return;}
    if(ed-st<145){
       int first=result.size();
       for(It j=st;j<ed;j++){
          int best=bound+1,at=-1;Word low{};
          for(int t=first;t<int(result.size());t++){
            Word v=common(result[t].w,j->w);
            int k=cost(v);if(k<best)best=k,at=t,low=v;
          }
          if(at<0)result.push_back(*j);
          else result[at].w=low,result[at].n+=j->n;
       }
       return;
    }
    int n=ed-st,c[12][32]={};
    for(It j=st;j<ed;j++)for(int d=0;d<12;d++)for(U v=j->w[d]^w[d];v;v&=v-1)c[d][countr_zero(v)]++;
    int best=0,x=-1,y=-1;
    for(int i=0;i<12;i++)for(int z=0;z<32;z++){
      int k=min(c[i][z],n-c[i][z]);if(k>best)best=k,x=i,y=z;
    }
    if(!best){result.push_back({w,count});return;}
    It mid=stable_partition(st,ed,[&](auto &a){return (a.w[x]>>y)&1;});
    solve(st,mid,bound);solve(mid,ed,bound);
}
int main(int ac,char**av){
 int bound=atoi(av[2]);set<V> req;int n;cin>>n;while(n--){V v;for(int &i:v)cin>>i;req.insert(ordered(v));}
 ifstream src(av[1],ios::binary);vector<G>ls(421);src.seekg(-421*24,ios::end);auto stop=src.tellg();
 src.read((char*)ls.data(),421*24);assert(src);src.seekg(0);
 vector<uint16_t>sub;long pairs=0;map<Key,Chart>tab;map<Key,vector<Bag>>blocks;
 map<V,array<long,6>> stats;
 while(src.tellg()!=stop){
   G hi,lo;W keep;uint16_t len;
   src.read((char*)&hi,24).read((char*)&lo,24).read((char*)&keep,8).read((char*)&len,2);
   assert(src&&len>0);sub.resize(len);src.read((char*)sub.data(),2*len);assert(src);
   V q=spectrum(ls[sub[0]]);for(int i=0;i<5;i++)q[i]+=popcount(hi[i]);q[5]=37;
   if(!req.count(ordered(q)))continue;
   W holes=(W(~hi[5])<<32)|W(~lo[5]);
   Key key={holes,q};auto it=tab.try_emplace(key,key).first;
   auto &chart=it->second;auto &vec=blocks[{chart.holes,chart.q}];
   stats[chart.q][0]+=len;
   for(auto ix:sub){
      G l=ls[ix],c=joint(l,hi);Visit v(l,hi);W open=Graph(c).exposed(~0ull);
      assert(popcount(open)==(keep?10:12));
      vector<W> options;
      if(keep)options.push_back(force(c,open));else options=forests(c,5);
      for(W J:options){
        v.mat[0][5]=v.mat[1][5]=0;
        for(W z=J;z;z&=z-1){
          int k=countr_zero(z),x=k&31;int side=1^(k>>5)^(popcount(U(x))&1);v.mat[side][5]|=1u<<x;
        }
        vec.push_back({chart.apply(v.mat),1}); stats[chart.q][1]++;
      }
   }
 }
 for(auto &[key,v]:blocks){
   result.clear();solve(v.begin(),v.end(),bound);
   auto &s=stats[key.second];s[2]++;s[3]+=result.size();s[4]=max(s[4],long(v.size()));
   long sum=0;
   for(auto a:result){
       auto x=a.w;sum+=a.n;s[5]+=cost(x);
       cout<<key.first;for(U u:x)cout<<" "<<u;for(int i:key.second)cout<<" "<<i;cout<<"\n";
   }
   assert(sum==int(v.size()));
 }
 for(auto [q,s]:stats){for(int d:q)cerr<<d<<" ";for(long u:s)cerr<<u<<" ";cerr<<endl;}
}
