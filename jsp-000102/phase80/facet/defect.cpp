#define main previous_main
#include "rectangle.cpp"
#undef main
// One deficient corner A. AB,CD run along the 38-axis; AC,BD along the 39-axis.
vector<L> goals={{39,42,44,44},{40,41,44,44},{40,42,43,44},{41,42,42,44},{41,42,43,43},{42,42,42,43}};
using S=array<int,3>;
map<V,vector<S>> legal;
map<S,int>the;
void go(int a){
 auto qa=cols[a];
 int known[24][24][24]; U yes[24][24]{};
 for(auto [b,c,d]:legal[qa])yes[b][d]|=1u<<c;
 U any=0;
 for(auto &p:yes)for(U m:p)any|=m;
 vector<uint8_t>cap(obs.size());
 vector<int>list[5][24];
 for(int b=0;b<a;b++)if((any>>col[b]&1)&&nh[a]+nh[b]>=5){
    int n=bound(gr[a],gr[b]);assert(n<=22);
    if(n>=17)list[nh[b]][n].push_back(b),cap[b]=n;
 }
 for(int hb=2;hb<=4;hb++)for(int hc=2;hc<=4;hc++){
   int hd=13-hb-hc-nh[a];if(hd<2||hd>4)continue;
   for(int u=17;u<=22;u++)for(int v=18;v<=22;v++){
      int xx=38-u,ww=39-v;
      vector<int>*bp=&list[hb][u],*cp=&list[hc][v];
      if(bp->empty()||cp->empty())continue;
      long left=0,right=0;
      assert(xx>=17); // replace if 22 actually occurs
      for(auto b:*bp)left+=adj[root[b]][hd][ww-17].size();
      for(auto c:*cp)right+=adj[root[c]][hd][xx-17].size();
      bool rev=left>right;int hz=hc,target=v;
      if(rev){swap(bp,cp);swap(xx,ww);hz=hb;target=u;}
      for(int b:*bp){
       auto&bv=adj[root[b]][hd][ww-17];
       for(int y:bv){
         int d=mv(op[b],y);U targetC=yes[col[b]][col[d]];
         if(!targetC)continue;
         auto&cv=adj[root[d]][hz][xx-17];
         visits+=min(cv.size(),cp->size());
         auto accept=[&](int c,int x){
            int w=lim[root[b]][y];
            int b0=rev?c:b,c0=rev?b:c;
            L s;for(int j=0;j<4;j++)s[j]=qa[j]+cols[b][j]+cols[c][j]+cols[d][j];
            sort(s.begin(),s.end());int f=find(goals.begin(),goals.end(),s)-goals.begin();
            assert(f==0);leaf(a,b0,c0,d,f,u,v,rev?x:w,rev?w:x);
         };
         if(cv.size()<=cp->size()){
          for(int z:cv){int c=mv(op[d],z);if(cap[c]==target&&(targetC>>col[c]&1))accept(c,lim[root[d]][z]);}
         }else for(int c:*cp)if(targetC>>col[c]&1){
              int x=rank_(c,d);if(x>=xx)accept(c,x);
         }
       }
      }
   }
 }
}
int main(int ac,char**av){
  setup();build();target_k=39;mode=-1;goals={goals[atoi(av[3])]};types=goals;files[0].open(av[4],ios::binary);assert(files[0]);
  int a=obs.size();obs.push_back({});cols.push_back({});nh.push_back(0);gr.push_back({});
  map<int,V>labels;
  for(int i=0;i<a;i++)labels[col[i]]=cols[i];
  ifstream s(av[1],ios::binary);G gg;int num=0,it=0;
  while(s.read((char*)gg.data(),10)){
   if(it++%atoi(av[2])!=0)continue;
   obs[a]=gg;gr[a]=graph(gg);cols[a]=spec(gg);nh[a]=16-cols[a][4];
   V r=cols[a];
   if(!legal.count(r))for(auto [i,b]:labels)for(auto [j,c]:labels)for(auto [k,d]:labels){
      if(r[4]+b[4]+c[4]+d[4]!=51)continue;
      L v;for(int f=0;f<4;f++)v[f]=r[f]+b[f]+c[f]+d[f];sort(v.begin(),v.end());
      if(find(goals.begin(),goals.end(),v)==goals.end())continue;
      legal[r].push_back({i,j,k});
   }
   if(legal[cols[a]].empty())continue;go(a);num++;
  }
  cerr<<num<<" "<<visits<<endl;cerr<<matchok[0]<<" "<<viable[0]<<" "<<post[0]<<" : ";for(long x:use[0])cerr<<" "<<x;cerr<<endl;
}

