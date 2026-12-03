#define main previous_main
#include "../../phase80/facet/rectangle.cpp"
#undef main
map<int,vector<G>> high;
void roles(const char* fname){
 ifstream f(fname);assert(f.good());G r;
 set<G> seen;
 while(f>>r[0]){
   for(int i=1;i<5;i++)f>>r[i];
   auto s=spec(r);int n=accumulate(s.begin(),s.end(),0);
   for(int d=0;d<5;d++)if((n==55&&s[d]==11)||(n==56&&s[d]==10)){
      V p{0,1,2,3,4};swap(p[d],p[4]);G g=Move(p,0).apply(r),best=g;
      for(auto &m:ops)best=min(best,m.apply(g));
      if(seen.insert(best).second)high[16-s[d]].push_back(best);
   }
 }
}
#ifndef JOIN
int main(int ac,char**av){
 setup();roles(av[1]);
 for(int i:where) high[nh[i]].push_back(obs[i]);
 for(auto&[h,anchors]:high){
   long counts[5][33]={};
   for(G u:anchors){auto g=graph(u);
   for(int b=0;b<int(obs.size());b++)if(nh[b]<=h&&h+nh[b]<=9)
     ++counts[nh[b]][bound(g,gr[b])];}
   for(int b=2;b<=min(4,h);b++)if(b+h<=9){cout<<h<<" "<<b<<" "<<anchors.size();
   for(int i=16;i<=25;i++)cout<<" "<<counts[b][i];cout<<endl;}
 }
}
#endif
