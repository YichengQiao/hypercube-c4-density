#include "common.hpp"
#ifdef GPU
#include "gpu.hpp"
#else
struct Filter{
 const Data&b;
 Filter(const Data&bank,const char*):b(bank){}
 template<class F>void pass(vector<Task>&t,F consume){
    for(U i=0;i<t.size();i++){
       auto a=t[i];int k=a.cap;if(k<0)continue;
       for(int j=a.lo;j<a.hi;j++){
          G g=joint(a.q,b.b[j]);
          if(greedy<5,1,3,2,0,4>(g)>k||greedy<4,0,2,3,1,5>(g)>k)continue;
          if(greedy<0,2,3,1,4,5>(g)>k||greedy<1,4,0,5,3,2>(g)>k||greedy<2,0,5,4,1,3>(g)>k||greedy<3,5,2,0,4,1>(g)>k)continue;
          consume(i,j);
       }
    }
 }
};
#endif
using Sta=array<long,6>;
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 Data b(argv[1]);int lim=atoi(argv[2]);Filter dev(b,argv[3]);
 auto start=clock();auto wall=chrono::steady_clock::now();
 long tot=0;int id=0;
 while(true){
   Jobs job(lim,b);if(!job.r.size())break;
   auto&t=job.t;vector<vector<Sheet>>out(t.size());
   vector<Sta>stat(job.r.size());vector<Checks>m(job.r.size());
   vector<int>best(t.size(),100);
   for(int loop:{0,1}){
      for(int i=0;i<int(t.size());i++){
          if(loop)t[i].cap=43-best[i^1];
          if(t[i].cap>=0)stat[t[i].id][3*loop]+=t[i].hi-t[i].lo;
      }
      dev.pass(t,[&](int i,int j){
          auto q=t.at(i);assert(j>=q.lo&&j<q.hi);
          auto&v=stat[q.id];v[3*loop+1]++;
          Sheet x(b.b[j],q.q);
          if(x.cost>q.cap||(loop&&x.cost<=21))return;
          if(!loop)best[i]=min(best[i],x.cost);
          v[3*loop+2]++;out[i].push_back(x);
      });
   }
   for(int i=0;i<int(t.size());i+=2){
      int k=t[i].id;
      for(auto &x:out[i])for(auto &y:out[i+1])m[k].check(x,y,job.r[k].H);
   }
   for(int k=0;k<int(job.r.size());k++){
      cout<<id++;
      for(auto v:stat[k])cout<<" "<<v;
      cout<<" "<<m[k].tests<<" "<<m[k].fit<<" "<<m[k].room<<" "<<m[k].failed<<"\n";
   }
   cout.flush();
 }
 cerr<<id<<" "<<double(clock()-start)/CLOCKS_PER_SEC<<" "<<chrono::duration<double>(chrono::steady_clock::now()-wall).count()<<endl;
}
