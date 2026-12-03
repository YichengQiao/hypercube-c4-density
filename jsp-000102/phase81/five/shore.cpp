#include "../../phase80/broad/geometry.hpp"
int pc(int x){return popcount((unsigned)x);}
int main(int argc,char**argv){
 int d=atoi(argv[1]),v=atoi(argv[2]),a0=atoi(argv[3]),b0=53-v-a0;assert(1<=d&&d<=6);
 geometry();
 vector<int>S=d?vector<int>{0,1,(1<<(d+1))-2}:vector<int>{0,1,2,3};
 int z=3,limit=(d==1?2:1)-(9-v)/2,lo=(15-v)/2, hi=max(lo,(b0+5)/6);
 if(limit<0)return 0;
 bool inner[128]={},bd[1024]={};
 vector<int>R;
 for(int a:S)inner[a]=true;
 set<int> ex;
 for(int a:S)for(int i=0;i<7;i++){
   int b=a^(1<<i),e=edge(a,i);
   if(!inner[b]){R.push_back(e);bd[e]=true;}
   else ex.insert(e);
 }
 for(int e:all_edges)if(endv(e)<128&&!bd[e])ex.insert(e);
 // Compute the pointwise stabilizer among ordinary axis permutations.
 array<int,7>p; iota(p.begin(),p.end(),0);
 vector<array<int,1024>> images;
 do{
   int mv[128]={}; for(int i=1;i<128;i++)mv[i]=mv[i&(i-1)]^(1<<p[countr_zero((unsigned)i)]);
   bool ok=true;for(int a:S)if(a!=mv[a])ok=false;if(!ok)continue;
   array<int,1024>I={};
   for(int e:all_edges)if(endv(e)<128)I[e]=edge(mv[e/8],p[e%8]);
   images.push_back(I);
 }while(next_permutation(p.begin(),p.end()));
 Shapes E;E.emplace();
 if(limit>=1)for(int a:ex){
   bool ok=true;for(auto&I:images)if(I[a]<a){ok=false;break;}
   if(ok)E.insert({a});
 }
 if(limit>=2)for(int a:ex){
   for(int b:ex)if(a<b){
    pair<int,int>best={min(a,b),max(a,b)};
    for(auto&I:images)best=min(best,pair{min(I[a],I[b]),max(I[a],I[b])});
    E.insert({best.first,best.second});
   }
 }
 cerr<<"setup "<<d<<" "<<E.size()<<endl;
 Shapes words;
 long trial=0,pass=0,cross=0;
 for(auto O:E){
   int t=R.size(), n=O.size(),all=((1<<n)-1)<<t;
   auto U=R; U.insert(U.end(),O.begin(),O.end());
   int deg[128]={},cnt[16384]={};
   vector<int>X[10],Y[10];
   auto walk=[&](auto&& self,int start,int size,int h,int m)->void{
     if(h==a0&&size>=lo&&size<=15-z-hi)X[size].push_back(m);
     if(h==b0&&size>=hi&&size<=15-z-lo)Y[size].push_back(m);
     if(size==15-z-lo)return;
     for(int j=start;j<int(U.size());j++){
       int e=U[j],a=e/8,b=endv(e);
       if(deg[a]==4-2*inner[a]||deg[b]==4-2*inner[b])continue;
       ++deg[a];++deg[b];
       int loss=0;for(int f:squares[e]){loss+=cnt[f];cnt[f]^=1;}
       self(self,j+1,size+1,h+6-2*loss,m|(1<<j));
       for(int f:squares[e])cnt[f]^=1;
       --deg[a];--deg[b];
     }
   };
   walk(walk,0,0,0,0);
   int L[8]={};Shape w;
   auto toggle=[&](int e){for(int f:squares[e]){
     int c=(cnt[f]^=1)?1:-1;L[f/256%8]+=c;L[f/2048]+=c;
   }};
   for(int a:S){w.push_back(edge(a,7));toggle(w.back());}
   auto push=[&](int m,int oh){
     for(;m;m&=m-1){w.push_back(U[countr_zero(unsigned(m))]+oh);toggle(w.back());}
   };
   auto pop=[&](int n){while(n--){toggle(w.back());w.pop_back();}};
   for(int r=lo;r<=15-z-hi;r++)for(int a:X[r]){
     push(a,0);
     for(int b:Y[15-z-r]){
       if(((a|b)&all)!=all||pc(a&b&~all)!=limit-n)continue;
       trial++;push(b,1024);
       assert(L[7]==v);
       bool ok=*min_element(L,L+8)==v;
       if(ok)++cross;
       if(ok)for(int e:w){
         bool hit=false;for(int f:squares[e])if(!cnt[f])hit=true;
         if(!hit){ok=false;break;}
       }
       if(ok){pass++; words.insert(canonical(w));}
       pop(15-z-r);
     }
     pop(r);
   }
 }
 cerr<<"result "<<trial<<" "<<cross<<" "<<pass<<" "<<words.size()<<endl;
 for(auto&s:words){for(int e:s)cout<<e<<" ";cout<<"\n";}
}
