#include<bits/stdc++.h>
using namespace std;
using U=unsigned; using W=uint64_t; using V=array<int,6>;
using Key=pair<W,V>;using Word=array<U,12>;
struct Iso{int out[6][32];V p;bool swap;
 Word transform(Word w)const{
  Word v{};
  for(int j=0;j<12;j++)for(U z=w[j];z;z&=z-1)v[6*((j>=6)^swap)+p[j%6]]|=1u<<out[j%6][countr_zero(z)];
  return v;
 }
};
struct Chart{
 Key key;vector<Iso> actions;
 Chart(Key k){
   auto [holes,q]=k;
   V r=q,p={0,1,2,3,4,5};sort(r.begin(),r.end()-1);
   int tr=0;
   for(int i=0;i<5;i++){int n=0;for(W z=holes;z;z&=z-1)n+=countr_zero(z)>>i&1;if(n>6)tr|=1<<i;}
   key={~0ull,r};
   do{
    bool ok=true;for(int i=0;i<5;i++)if(q[i]!=r[p[i]])ok=false;if(!ok)continue;
    int y[64];for(int x=0;x<64;x++){
      int v=0;for(int d=0;d<6;d++)v|=(((x^tr)>>d)&1)<<p[d];y[x]=v;
    }
    W h=0;for(W z=holes;z;z&=z-1)h|=1ull<<y[countr_zero(z)];
    if(h>key.first)continue;if(h<key.first){actions.clear();key.first=h;}
    Iso a;a.p=p;a.swap=false;
    for(int d=0;d<6;d++)for(int k=0;k<32;k++){
      int m=(1<<d)-1,x=(k&m)|((k&~m)<<1),l=(1<<p[d])-1;
      a.out[d][k]=(y[x]&l)|((y[x]>>1)&~l);
    }
    actions.push_back(a);a.swap=true;actions.push_back(a);
   }while(next_permutation(p.begin(),p.end()-1));
   assert(!actions.empty());
 }
 Word apply(Word a)const{
   Word best;best.fill(~0u);for(const auto&f:actions)best=min(best,f.transform(a));return best;
 }
};
int size(Word w){int n=0;for(U u:w)n+=popcount(u);return n;}
Word both(Word a,Word b){for(int i=0;i<12;i++)a[i]&=b[i];return a;}
using Rec=pair<Word,int>;
struct Bucket{Word core;vector<Rec> list;};
using It=vector<Rec>::iterator;
void split(It i,It j,int threshold,vector<Bucket>&out){
 Word core=i->first;
 for(auto p=i+1;p<j;p++)core=both(core,p->first);
 if(size(core)>=threshold){out.push_back({core,vector<Rec>(i,j)});return;}
 if(j-i<=180){
   int start=out.size();
   while(i!=j){
     int best=-1,score=threshold-1;
     for(int t=start;t<int(out.size());t++){
       int k=size(both(out[t].core,i->first));if(k>score)score=k,best=t;
     }
     if(best<0)out.push_back({i->first,{*i}});
     else{out[best].core=both(out[best].core,i->first);out[best].list.push_back(*i);}
     ++i;
   }
   return;
 }
 int c[384]={};for(auto p=i;p<j;p++)for(int d=0;d<12;d++)
   for(U z=p->first[d]^core[d];z;z&=z-1)c[32*d+countr_zero(z)]++;
 int best=0;for(int d=1;d<384;d++)if(abs(2*c[d]-(j-i))<abs(2*c[best]-(j-i)))best=d;
 auto mid=stable_partition(i,j,[&](auto r){return r.first[best/32]>>(best%32)&1;});
 assert(i<mid&&mid<j);split(i,mid,threshold,out);split(mid,j,threshold,out);
}
int main(int ac,char**av){
 ios::sync_with_stdio(false);cin.tie(nullptr);W h;map<Key,Chart> cache;
 map<Key,vector<Rec>> jobs;int n=0;
 while(cin>>h){
   Word w;V q;for(auto &a:w)cin>>a;for(auto&i:q)cin>>i;assert(cin&&size(w)==247);
   Key k={h,q};auto &g=cache.try_emplace(k,k).first->second;
   jobs[g.key].push_back({g.apply(w),n++});
 }
 cerr<<n<<" "<<cache.size()<<" "<<jobs.size()<<endl;cache.clear();
 for(auto&[k,v]:jobs)sort(v.begin(),v.end());
 for(int a=2;a<ac;a++){
   int gap=atoi(av[a]);map<V,long> counts;
   ofstream out(string(av[1])+"/group"+av[a]),ix(string(av[1])+"/index"+av[a]);
   vector<bool> used(n);
   for(auto &[k,v]:jobs){
     vector<Bucket>b;split(v.begin(),v.end(),247-gap,b);
     for(auto &r:b){
       assert(size(r.core)>=247-gap);out<<k.first;
       for(auto w:r.core)out<<" "<<w;for(auto u:k.second)out<<" "<<u;out<<"\n";
       for(auto [w,i]:r.list){
          assert(!used[i]&&both(w,r.core)==r.core);used[i]=true;ix<<i<<" ";
       }
       ix<<"\n";counts[k.second]++;
     }
   }
   assert(count(used.begin(),used.end(),true)==n);
   cerr<<gap;for(auto [k,m]:counts)cerr<<" "<<m;cerr<<endl;
 }
}
