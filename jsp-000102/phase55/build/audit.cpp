#include <array>
#include <algorithm>
#include <bitset>
#include <ctime>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
int cnt(int x){return __builtin_popcount(x);}
struct Pair{int bit,key;}; vector<Pair> ds;int pairs[256];
struct Row{unsigned char degree,winner,necessary;};
unordered_map<unsigned long long,Row> cache;
Row get(int publicBans,int forbidden){
 unsigned long long key=(unsigned long long)publicBans*256+forbidden;
 auto it=cache.find(key);if(it!=cache.end())return it->second;
 int best=-1,choice=0,must=255;
 for(int m=(255^forbidden);;m=(m-1)&(255^forbidden)){
  int k=cnt(m);if(k>=best&&!(pairs[m]&publicBans)){
   if(k>best){best=k;choice=m;must=255;}must&=m;
  }if(m==0)break;
 }
 Row r{(unsigned char)best,(unsigned char)choice,(unsigned char)must};cache[key]=r;return r;
}
using Graph=array<int,256>;
struct Slice{vector<int> roots;vector<array<int,3>> faces;array<int,256> pos;};
struct Test{
 const Graph&g;const Slice&slice;int goal;long long nodes=0;
 vector<int> restrictions,omit;
 bool has(){
  ++nodes;array<int,64> pick,must;int sum=0;
  for(int i=0;i<64;i++){
   auto r=get(restrictions[i],omit[i]);int old=g[slice.roots[i]];
   pick[i]=(cnt(old)==r.degree&&!(old&omit[i])&&!(pairs[old]&restrictions[i]))?old:r.winner;
   must[i]=r.necessary;sum+=r.degree;
  }if(sum<goal)return false;
  unsigned long long charged=0;int ba=-1,bb=0,bdir=0,rank=-1;
  for(auto [i,j,b]:slice.faces)if((pick[i]&pick[j]&b)==b){
   int a=(must[i]&b)==b,c=(must[j]&b)==b;
   auto mask=(1ULL<<i)|(1ULL<<j);
   if(a&&c&&!(charged&mask)){charged|=mask;if(--sum<goal)return false;}
   if(a+c>rank){ba=i;bb=j;bdir=b;rank=a+c;}
  }
  if(ba<0)return true;
  // A physical square cannot contain all four edges. Branch on a particular missing edge.
  for(int i:{ba,bb})for(int b=bdir;b;b&=b-1){int d=b&-b;omit[i]^=d;bool yes=has();omit[i]^=d;if(yes)return true;}
  return false;
 }
};
int main(int argc,char**argv){
 if(argc!=2)return 2;
 for(int a=0;a<8;a++)for(int b=0;b<a;b++){int dir=(1<<a)|(1<<b),key=1<<ds.size();ds.push_back({dir,key});
  for(int m=0;m<256;m++)if((m&dir)==dir)pairs[m]|=key;}
 vector<Slice> slices;
 for(int axis=0;axis<256;axis++)if(cnt(axis)==3||(cnt(axis)==4&&(axis&1)))for(int s=0;s<2;s++)for(int t=0;t<2;t++){
  Slice z;z.pos.fill(-1);
  for(int x=0;x<256;x++)if((cnt(x)&1)==s&&(cnt(axis&x)&1)==t){z.pos[x]=z.roots.size();z.roots.push_back(x);}
  for(int x:z.roots)for(auto f:ds){int y=x^f.bit;if(y>x&&z.pos[y]>=0)z.faces.push_back({z.pos[x],z.pos[y],f.bit});}
  slices.push_back(z);
 }
 unsigned char input[256];ifstream in(argv[1],ios::binary);long long nodes=0,total=0,extra=0,already=0,ecount=0;int s=0;clock_t st=clock();
 while(in.read((char*)input,256)){
  Graph old;copy(input,input+256,old.begin());int row[256]={};
  for(int x=0;x<256;x++)for(auto f:ds)if((old[x^f.bit]&f.bit)==f.bit)row[x]|=f.key;
  for(int j=0;j<(int)slices.size();j++){
   auto&z=slices[j];int banInternal=0,base=0;
   for(auto f:ds)if(z.pos[z.roots.front()^f.bit]>=0)banInternal|=f.key;
   Test raw{old,z};for(int x:z.roots){raw.restrictions.push_back(row[x]&~banInternal);raw.omit.push_back(0);base+=cnt(old[x]);}
   raw.goal=base+1;if(raw.has())return 3;nodes+=raw.nodes;total++;
   // At every 53rd library index, inspect both exterior signs using direct frozen corners.
   if(s%53)continue;
   for(int toggle=0;toggle<2;toggle++){
    int xstart=(37*j+7*s)%256,selected=-1,axis=0;
    int shore=cnt(z.roots.front())&1;
    for(int off=0;off<256 && selected<0;off++){
     int x=xstart^off;if(z.pos[x]>=0||(cnt(x)&1)!=shore)continue;
     for(int i=0;i<8;i++)if(((old[x]>>i)&1)==toggle){
      bool eligible=true;int touched=0;
      for(auto f:ds)if((f.bit>>i&1)&&(old[x]&(f.bit^(1<<i)))){
       int y=x^f.bit;
       if(z.pos[y]>=0)touched++;
       else if(!toggle&&(old[y]&f.bit)==f.bit)eligible=false;
      }
      if(eligible&&touched>=2){selected=x;axis=i;break;}
     }
    }if(selected<0)continue;
    Graph g=old;int bit=1<<axis,y=selected^bit;g[selected]^=bit;g[y]^=bit;
    Test test{g,z};test.goal=base+(toggle?2:0);
    for(int x:z.roots){
     int banned=0;for(auto f:ds)if(z.pos[x^f.bit]<0&&(g[x^f.bit]&f.bit)==f.bit)banned|=f.key;
     test.restrictions.push_back(banned);test.omit.push_back(0);
    }
    if(test.has())return 4;nodes+=test.nodes;extra++;ecount+=toggle;
   }
  }s++;
 }
 cout<<total<<" "<<extra<<" "<<ecount<<" "<<nodes<<" "<<double(clock()-st)/CLOCKS_PER_SEC<<"\n";
}
