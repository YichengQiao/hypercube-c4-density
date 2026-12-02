#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
int pc(int x){return __builtin_popcount(x);}
int pair_id[8][8],pmask[256];vector<int> flip,ordered;
struct Local {unsigned char d,must,pick;};
unordered_map<int,Local> rowcache;
Local lookup(int banned){
 auto it=rowcache.find(banned);if(it!=rowcache.end())return it->second;
 Local o={0,255,0};bool first=true;
 for(int m:ordered){
  if(!first&&pc(m)<o.d)break;
  if(pmask[m]&banned)continue;
  if(first){o.d=pc(m);o.pick=m;first=false;}o.must&=m;
 }
 rowcache[banned]=o;return o;
}
struct Board {vector<int> nodes;vector<array<int,4>> links;int internal=0;};
vector<Board> make_boards(vector<int> sizes){
 vector<Board> all;int parts=sizes.size();
 // Enumerate set partitions by placing each next physical axis into an old block or a new last block.
 vector<int> blocks;
 auto rec=[&](auto&&self,int axis)->void{
  if(axis==8){
   if((int)blocks.size()!=parts)return;
   vector<int> actual;for(int b:blocks)actual.push_back(pc(b));sort(actual.begin(),actual.end());if(actual!=sizes)return;
   vector<Board> family(1<<parts);int index[256],label[256];int internal=0;
   for(int e=0;e<28;e++)for(int b:blocks)if((b&flip[e])==flip[e])internal|=1<<e;
   for(int x=0;x<256;x++){
    int f=0;for(int b:blocks)f=f*2+(pc(x&b)%2);
    label[x]=f;index[x]=family[f].nodes.size();family[f].nodes.push_back(x);
   }
   for(int x=0;x<256;x++)for(int e=0;e<28;e++)if((internal>>e&1)&&x<(x^flip[e])){
    int y=x^flip[e];if(label[y]!=label[x])abort();
    family[label[x]].links.push_back({index[x],index[y],e,flip[e]});
   }
   for(auto &b:family){b.internal=internal;all.push_back(move(b));}return;
  }
  for(int i=0;i<(int)blocks.size();i++){blocks[i]^=1<<axis;self(self,axis+1);blocks[i]^=1<<axis;}
  if((int)blocks.size()<parts){blocks.push_back(1<<axis);self(self,axis+1);blocks.pop_back();}
 };rec(rec,0);return all;
}
struct Solver{
 const Board &b;const unsigned char *seed;vector<int> ban;int base=0,best=0,cap,nodes=0;bool cutoff=false;
 vector<int> witness;
 Solver(const Board &board,const unsigned char *s,int *threat,int budget):b(board),seed(s),cap(budget){
  for(int x:b.nodes){ban.push_back(threat[x]&~b.internal);base+=pc(seed[x]);witness.push_back(seed[x]);}
  best=base;
 }
 void dfs(){
  if(nodes>=cap){cutoff=true;return;}nodes++;
  array<Local,128> rows;int bound=0;
  for(unsigned i=0;i<b.nodes.size();i++){
   rows[i]=lookup(ban[i]);int old=seed[b.nodes[i]];
   if(pc(old)==rows[i].d&&!(pmask[old]&ban[i]))rows[i].pick=old;
   bound+=rows[i].d;
  }
  if(bound<=best)return;
  array<bool,128> marked{};int u=-1,v=-1,e=-1,priority=-1;
  for(auto link:b.links){
   auto [a,c,idx,dir]=link;
   if((rows[a].pick&rows[c].pick&dir)!=dir)continue;
   int fa=(rows[a].must&dir)==dir,fc=(rows[c].must&dir)==dir;
   if(fa&&fc&&!marked[a]&&!marked[c]){marked[a]=marked[c]=true;bound--;if(bound<=best)return;}
   if(fa+fc>priority){priority=fa+fc;u=a;v=c;e=idx;if(fa>fc)swap(u,v);}
  }
  if(u<0){best=bound;for(unsigned i=0;i<b.nodes.size();i++)witness[i]=rows[i].pick;return;}
  ban[u]^=1<<e;dfs();ban[u]^=1<<e;
  ban[v]^=1<<e;dfs();ban[v]^=1<<e;
 }
};
int main(int argc,char**argv){
 if(argc!=5 && argc!=6)return 2;
 bool spike=(argc==6 && string(argv[5])=="spike");
 bool erase=(argc==6 && string(argv[5])=="erase");
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){int e=flip.size();int f=(1<<i)|(1<<j);flip.push_back(f);pair_id[i][j]=pair_id[j][i]=e;
  for(int m=0;m<256;m++)if((m&f)==f)pmask[m]|=1<<e;}
 for(int m=0;m<256;m++)ordered.push_back(m);
 stable_sort(ordered.begin(),ordered.end(),[](int a,int b){return pc(a)>pc(b);});
 vector<int> sizes;for(char c:string(argv[2]))sizes.push_back(c-'0');sort(sizes.begin(),sizes.end());
 auto boards=make_boards(sizes);int cap=stoi(argv[3]);ifstream input(argv[1],ios::binary);ofstream output(argv[4]);
 unsigned char g[256];int seed_number=0;
 while(input.read((char*)g,256)){
  clock_t t0=clock();int threat[256]={},size=0;
  for(int x=0;x<256;x++){
   size+=pc(g[x]);for(int j=0;j<28;j++)if((g[x^flip[j]]&flip[j])==flip[j])threat[x]|=1<<j;
  }size/=2;int won=0,unknown=0,peak=size,untouched=0,exterior=0,filtered=0;long long nodes=0;
  for(unsigned id=0;id<boards.size();id++){
   const auto &bd=boards[id];
   if(spike||erase){
    int idx[256];fill(idx,idx+256,-1);for(unsigned u=0;u<bd.nodes.size();u++)idx[bd.nodes[u]]=u;
    int shore=pc(bd.nodes[0])%2;
    Solver original(bd,g,threat,cap);
    Local reference[128];int charged[128]={},upper=0;
    for(unsigned u=0;u<bd.nodes.size();u++){reference[u]=lookup(original.ban[u]);upper+=reference[u].d;}
    for(auto [a,b,e,dir]:bd.links)if(!charged[a]&&!charged[b] && (reference[a].must&reference[b].must&dir)==dir){
     charged[a]=charged[b]=dir;upper--;}
    for(int x=0;x<256;x++)if(pc(x)%2==shore && idx[x]<0){
     for(int i=0;i<8;i++)if(bool(g[x]>>i&1)==erase){
      exterior++;
      array<int,7> changed{},bits{};int ct=0;bool blocked=false;
      for(int js=g[x]&~(1<<i);js;js&=js-1){int j=__builtin_ctz(js),e=pair_id[i][j];
       int y=x^flip[e];
       if(idx[y]<0){if(!erase && (g[y]&flip[e])==flip[e]){blocked=true;break;}}
       else {changed[ct]=idx[y];bits[ct++]=1<<e;}
      }
      if(blocked || (erase && ct<2)){filtered++;continue;}
      int bound=upper;
      for(int j=0;j<ct;j++){int u=changed[j],extra=bits[j],before=original.ban[u];
       const auto after=lookup(erase?(before&~extra):(before|extra));
       bound+=int(after.d)-int(reference[u].d);
       if(charged[u] && (after.must&charged[u])!=charged[u])bound++;
      }
      if(bound<original.base+(erase?2:0)){untouched++;nodes++;continue;}
      Solver trial=original;trial.best=trial.base+(erase?1:-1);
      for(int j=0;j<ct;j++)if(erase)trial.ban[changed[j]]&=~bits[j];else trial.ban[changed[j]]|=bits[j];
      trial.dfs();nodes+=trial.nodes;untouched+=trial.nodes==1;
      if(trial.cutoff){unknown++;output<<"U "<<seed_number<<" "<<id<<" "<<x<<" "<<i<<"\n";}
      if(trial.best>=trial.base+(erase?2:0)){won++;int n=size+(erase?-1:1)+trial.best-trial.base;peak=max(peak,n);
       output<<"S "<<seed_number<<" "<<id<<" "<<x<<" "<<i<<" "<<n;
       for(unsigned j=0;j<bd.nodes.size();j++)if(g[bd.nodes[j]]!=trial.witness[j])output<<" "<<bd.nodes[j]<<" "<<trial.witness[j];
       output<<"\n";}
     }
    }continue;
   }
   Solver s(bd,g,threat,cap);s.dfs();nodes+=s.nodes;untouched+=s.nodes==1;
   if(s.cutoff){unknown++;output<<"U "<<seed_number<<" "<<id<<"\n";}
   if(s.best>s.base){
    won++;int n=size+s.best-s.base;peak=max(peak,n);
    output<<"W "<<seed_number<<" "<<id<<" "<<n;
    for(unsigned i=0;i<s.b.nodes.size();i++)if(g[s.b.nodes[i]]!=s.witness[i])
     output<<" "<<s.b.nodes[i]<<" "<<s.witness[i];
    output<<"\n";
   }
  }
  cout<<seed_number++<<" "<<boards.size()<<" "<<peak<<" "<<won<<" "<<unknown<<" "<<untouched<<" "<<nodes<<" "<<exterior<<" "<<filtered<<" "<<double(clock()-t0)/CLOCKS_PER_SEC<<"\n"<<flush;
 }
}
