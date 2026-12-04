#include "frame.hpp"
using U=uint32_t;using B=uint64_t;
struct Complete{
 Frame a; int L;
 int idx[2048][8]{},deg[256]{},fs[1792]{},pcost=0;
 vector<Face> faces;
 vector<int> neighbors[2048];
 array<int,15> w{};
 U mask;
 bool add[2048]{},del[2048]{},bl[1792]{};
 int fixed[1792]{};
 B hit[2048]{},key[1792]{},base=0,must=0;
 vector<int> active;
 int weak[4],minreq[2048];
 long long partial[8]{},boards=0,ends=0,pass=0;
 int timestamp=0,seen[2048]{};
 Complete(int l,int r,int L):a(l,r),L(L){
  for(int x=0;x<256;x++)for(int i=0;i<8;i++)if(!(x>>i&1))
   for(int j=0;j<i;j++)if(!(x>>j&1)){
    auto f=square(edge(x,i),j);
    for(int e:f){idx[e][(e%8)^i^j]=faces.size();
      for(int g:f)if(g!=e)neighbors[e].push_back(g);}
    faces.push_back(f);
   }
  for(int i=0;i<4;i++)add[w[7+i]=a.plus[i]]=true;
  for(int i=0;i<1792;i++)for(int e:faces[i])fixed[i]+=add[e];
 }
 void prepare(U v){
    mask=v|a.reached[0];fill(bl,bl+1792,false);
    for(int j=0;j<4;j++){int e=w[j+7];weak[j]=3-popcount((mask>>(7*j))&127);
      int off=7*j;for(int k=0;k<8;k++)if(e%8!=k&&((mask>>off++)&1))bl[idx[e][k]]=true;
    }
    // Required lower bound on the number of original blockers for an extra addition.
    for(int x=0;x<256;x++)for(int k=0;k<8;k++)if(!(x>>k&1)){
        int e=edge(x,k);minreq[e]=1;
        for(int j=0;j<4;j++)if(weak[j]>0){
            int f=a.plus[j];
            if(f/8!=x&&endv(f)!=x&&f/8!=endv(e)&&endv(f)!=endv(e))minreq[e]=max(minreq[e],1+weak[j]);
        }
        for(int i=0;i<4;i++)if(weak[i]>0)for(int j=0;j<i;j++)if(weak[j]>0){
            auto adjacent=[](int e,int f){return e/8==f/8||endv(e)==f/8||e/8==endv(f)||endv(e)==endv(f);};
            if(!adjacent(a.plus[i],a.plus[j])&&!adjacent(e,a.plus[i])&&!adjacent(e,a.plus[j]))minreq[e]=3;
        }
    }
    pcost=count_if(fixed,fixed+1792,[](int i){return i>=2;});
 }
 bool put(int e,int n){
  w[n]=e;del[e]=true;deg[e/8]++;deg[endv(e)]++;
  for(int k=0;k<8;k++)if(k!=e%8){
    int q=idx[e][k],i=fs[q]++;
    if(i==0){
      B b=key[q]=1ull<<(n*8+k);
      if(fixed[q]){base|=b;if(bl[q])must|=b;else if(fixed[q]==1)pcost++;}
      for(int f:faces[q]){if(hit[f]==0)active.push_back(f);hit[f]|=b;}
    }
  }
  return pcost<=L&&max(deg[e/8],deg[endv(e)])<=4;
 }
 void undo(int e){
  del[e]=false;deg[e/8]--;deg[endv(e)]--;
  for(int k=7;k>=0;k--)if(k!=e%8){
     int q=idx[e][k];
     if(!--fs[q]){B b=key[q];key[q]=0;must&=~b;base&=~b;
       if(fixed[q]==1&&!bl[q])pcost--;
       for(int j=3;j>=0;j--){int f=faces[q][j];hit[f]^=b;if(!hit[f])active.pop_back();}
     }
  }
 }
 void end(){
  ends++;
  int tags[105],nt=0,C=0,p=0,F=0;
  int count[8]{},privateN[7]{};
  int marks[1792]{};
  for(int j=0;j<15;j++)for(int k=0;k<8;k++)if(k!=w[j]%8){
     int q=idx[w[j]][k];if(!marks[q])tags[nt++]=q;marks[q]|=1<<j;
  }
  for(int i=0;i<nt;i++){
    int q=tags[i],d=marks[q]&127,b=marks[q]>>7,k=popcount(unsigned(b));
    C+=popcount(unsigned(marks[q]))/2;
    if(k>=2)p++;
    if((k&1)&&d && (!fixed[q]||bl[q]||k==3)){
       F++;if(has_single_bit(unsigned(d)))privateN[countr_zero(unsigned(d))]++;
       if(k==1)count[countr_zero(unsigned(b))]++;
    }
  }
  if(C>22+L||F<22||p>C-22||*min_element(privateN,privateN+7)<2)return;
  int needed=0;
  for(int j=0;j<8;j++){
     if(!count[j])return;
     needed+=max(0,3-count[j]);
  }
  if(needed>2+p*2)return;
  pass++;cout<<105-2*C;
  for(int x:w)cout<<' '<<x;
  cout<<'\n';
 }
 void full(){
  boards++;
  vector<pair<int,int>> ops;
  for(int e:active)if(!del[e]&&!add[e]&&!a.old[e]&&!(must&hit[e])){
    int k=popcount(hit[e]&~base);
    if(k<minreq[e])continue;
    ops.emplace_back(-k,e);
  }
  sort(ops.begin(),ops.end());
  auto visit=[&](auto&& self,int j,int i,B have){
     if(j==15){
       {
         B odd=0,two=0,once=0,mm=0,ms=0;
         for(int h=7;h<15;h++){B x=hit[w[h]];odd^=x;two|=once&x;once|=x;}
         B good=odd&(~base|must|two);
         if(popcount(good)<22)return;
         for(int h=0;h<7;h++){B x=hit[w[h]];mm|=ms&x;ms|=x;}
         if(popcount(mm|once)>22+L)return;
         for(int h=0;h<7;h++)if(popcount(good&hit[w[h]]&~mm)<2)return;
       }
       end();return;
     }
     int n=popcount(have);
     for(;i<int(ops.size());i++){
       auto [k,e]=ops[i];if(n-(15-j)*k<22)break;
       B next=have|hit[e];if(popcount(next)-(14-j)*k<22)continue;
       w[j]=e;self(self,j+1,i+1,next);
     }
  };
  visit(visit,11,0,base);
 }
 void rec(int n){
    partial[n]++;
    if(n==7){full();return;}
    vector<int> next;
    timestamp++;
    for(int e:active)if(!del[e]&&!add[e]&&!a.old[e]&&!(must&hit[e])){
       if(popcount(hit[e]&~base)+(7-n)<minreq[e])continue;
       for(int f:neighbors[e])if(seen[f]!=timestamp&&!add[f]&&!del[f]){seen[f]=timestamp;next.push_back(f);}
    }
    for(int e:next){if(put(e,n))rec(n+1);undo(e);}
 }
 void run(array<int,7> m,int n){
    if(n<4)return;
    bool ok=true;
    for(int k=0;k<=n;k++)ok=put(m[k],k)&&ok;
    if(ok)rec(n+1);
    for(int k=n;k>=0;k--)undo(m[k]);
 }
};
