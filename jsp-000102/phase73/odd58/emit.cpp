#include "../../phase72/bulk/common.hpp"
struct Node{int l,h,a,b,s;G g;};
struct Low{G g;int ix;};
vector<Node>tree;
using L=vector<Low>;
int count(G g){int s=0;for(auto w:g)s+=popcount(w);return s;}
int make(L&low,int l,int h){
  int ix=tree.size();tree.push_back({});
  int c[6][32]={}; G g=low[l].g;
  for(int pos=l;pos<h;pos++){
   g=joint(g,low[pos].g);
   for(int i=0;i<6;i++)for(U t=low[pos].g[i];t;t&=t-1)c[i][countr_zero(t)]++;
  }
  int x=-1,y=-1;
  if(l+1<h){
   int best=0,r=-1,s=-1;
   for(int i=0;i<6;i++)for(int j=0;j<32;j++){
     int u=min(c[i][j],h-l-c[i][j]);if(u>best)best=u,r=i,s=j;
   }
   assert(best);
   int k=stable_partition(low.begin()+l,low.begin()+h,[&](auto& v){return (v.g[r]>>s)&1;})-low.begin();
   x=make(low,l,k);y=make(low,k,h);
  }
  tree[ix]=Node{l,h,x,y,count(g),g};return ix;
}
template<int k> void exposed(G g,U odd,U even,U&u,U&v){u|=flip<k>(even)&g[k];v|=flip<k>(odd&g[k]);}
template<int...k> W hood(G g,W x){
 U u=0,v=0;(exposed<k>(g,U(x),U(x>>32),u,v),...);return W(u)+ (W(v)<<32);
}
W force(G g,W open){
 W keep=0,all=~0ull;
 while(open){
   keep|=open;
   all&=~(open|hood<0,1,2,3,4,5>(g,open));
   if(!all)break;
   open=Graph(g).exposed(all);
 }
 return keep;
}
G reject(G g,W v){
  U even=v>>32;
  G w={flip<0>(even),flip<1>(even),flip<2>(even),flip<3>(even),flip<4>(even),flip<5>(even)};
  for(int j=0;j<6;j++)w[j]&=g[j]&U(v);
  return w;
}
struct Hit{W w;int pos;};
struct Pair{
 const L&low;G high;vector<Hit>fit;long exact=0,tested=0;
 void walk(int i){
    const Node&n=tree[i];
    if(n.s>=94){
       auto c=joint(n.g,high);tested++;
       if(greedy<5,1,3,2,0,4>(c)>27||greedy<4,0,2,3,1,5>(c)>27)return;
       W open=Graph(c).exposed(~0ull,27);int h=popcount(open);
       if(h<10)return;
       if(n.a==-1){
          W w=h==10?force(c,open):0;fit.push_back({w,n.l});return;
       }
       if(h==10 && n.h-n.l>=4){
          W w=force(c,open);
          auto ban=reject(high,w);int sz=popcount(w);
          if(sz==37 || n.h-n.l<28){
             for(int a=n.l;a<n.h;a++){
                 if(joint(low[a].g,ban)!=G{})continue;
                 if(sz==37)fit.push_back({w,a});
                 else{
                    G d=joint(low[a].g,high);W v=Graph(d).exposed(~0ull,27);exact++;
                    if(popcount(v)==10)fit.push_back({force(d,v),a});
                 }
             }
             return;
          }
       }
    }
    walk(n.a);walk(n.b);
 }
};
struct Block{G core;W keep;vector<uint16_t> members;};
void add(vector<Block>&b,G low,W keep,int lim,uint16_t id){
  int score=lim-1,k=-1;
  for(int i=0;i<int(b.size());i++){
     if(bool(keep)!=bool(b[i].keep))continue;
     int s=count(joint(b[i].core,low))+popcount(b[i].keep&keep);
     if(!keep)s+=37;
     if(s>score){score=s;k=i;}
  }
  if(k<0)b.push_back({low,keep,{id}});
  else {b[k].core=joint(low,b[k].core);b[k].keep&=keep;b[k].members.push_back(id);}
}
int main(int argc,char**argv){
  Data db(argv[1]);int step=atoi(argv[2]),n;cin>>n;
  set<V> ok;while(n--){V v;for(int&i:v)cin>>i;ok.insert(v);}
  map<pair<V,U>,L> input;
  int ix;while(cin>>ix){
    G v;for(auto&u:v)cin>>u;v=base.push(v);
    assert((ordered(spectrum(v))==V{19,19,21,21,21,27}));
    input[{spectrum(v),v[5]}].push_back({v,ix});
  }
  ofstream stream; if(argc>3){stream.open(argv[3],ios::binary);assert(stream);} int id=0;
  for(auto&[key,low]:input){
    tree.clear();make(low,0,low.size());
    Pair run{low};int all=0,found=0;long fit=0,free=0;vector<Block> b;long grouped[4]={};
    for(auto [q,r]:db.spec){
       if(q[5]!=24)continue;
       V z;for(int i=0;i<5;i++)z[i]=q[i]+key.first[i];z[5]=37;
       if(!ok.count(ordered(z)))continue;
       for(int j=r.first;j<r.second;j++){
           if(all++%step)continue;
           run.high=db.b[j];run.fit.clear();run.walk(0);
           fit+=run.fit.size();found+=!run.fit.empty();
           for(auto a:run.fit)free+=!a.w;
           for(int k=2;k<3;k++){
              b.clear();
              for(auto a:run.fit)add(b,low[a.pos].g,a.w,160-5*k,low[a.pos].ix);
              grouped[k]+=b.size();
              if(stream.is_open())for(auto &r:b){
                 uint16_t n=r.members.size();
                 stream.write((const char*)&j,4).write((const char*)&r.core,24).write((const char*)&r.keep,8).write((const char*)&n,2);
                 stream.write((const char*)r.members.data(),2*n);
              }
           }
       }
    }
    cout<<id++<<" "<<low.size()<<" "<<all<<" "<<found<<" "<<run.tested<<" "<<run.exact<<" "<<fit<<" "<<free;
    for(long v:grouped)cout<<" "<<v;cout<<endl;
  }
}
