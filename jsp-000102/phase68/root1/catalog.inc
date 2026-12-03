// Compare the 20+20 level builder with a 16-join enumeration on two physical Q3s.
#include <cstdio>
using WordsBySize=std::array<std::vector<int>,13>;
std::array<WordsBySize,4096> horizontal;
std::array<int,4096> maximum{};
std::array<int,256> joinEdges{};
int localbit(int x,int a){return 4*a+(x&((1<<a)-1))+((x>>(a+1))<<a);}
void prepareAudit(){
 std::vector<int> faces;
 for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)for(int x=0;x<8;x++)if(!(x&((1<<a)|(1<<b))))
   faces.push_back((1<<localbit(x,a))|(1<<localbit(x^(1<<b),a))|
                   (1<<localbit(x,b))|(1<<localbit(x^(1<<a),b)));
 assert(faces.size()==6);
 std::array<bool,4096> legal{};
 for(int m=0;m<4096;m++){legal[m]=true;for(int q:faces)if((q&m)==q)legal[m]=false;}
 for(int avail=0;avail<4096;avail++)for(int choice=avail;;choice=(choice-1)&avail){
    if(legal[choice]){int n=std::popcount(unsigned(choice));horizontal[avail][n].push_back(choice);maximum[avail]=std::max(maximum[avail],n);}
    if(!choice)break;
 }
 for(int j=0;j<256;j++)for(int a=0;a<3;a++)for(int x=0;x<8;x++)
   if(!(x&(1<<a)) && ((j>>x)&(j>>(x^(1<<a)))&1))joinEdges[j]|=1<<localbit(x,a);
}
bool physical(U w,int holes,L word){
 auto select=[&](int x,int d)->bool{
  if(d==4)return word>>(24+x)&1;
  if(d==3)return (x&16)?!(holes>>(x&7)&1):bool(w>>(24+(x&7))&1);
  int low=x&15,ix=8*d+(low&((1<<d)-1))+((low>>(d+1))<<d);
  return (x&16)?bool(word>>ix&1):bool(w>>ix&1);
 };
 for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)for(int x=0;x<32;x++)
  if(!(x&((1<<a)|(1<<b)))&&select(x,a)&&select(x,b)&&select(x^(1<<a),b)&&select(x^(1<<b),a))return false;
 return true;
}
int main(){
 init();prepareAudit();U w;int h,c;
 while(std::cin>>w>>h>>c){
  Map m{};m.w=w;m.cap[h]=c;int bits[8]={0,1,2,3,4,5,6,7};m.hp.initialize(bits);active_holes=h;
  auto&expect=exactLevels(m);std::array<std::vector<L>,2> got;
  int N[2]={};for(int k=0;k<3;k++)for(int t=0;t<2;t++)N[t]|=((w>>(8*k+4*t))&15)<<(4*k);
  int far=255^h,forbid=joinEdges[far],nearHeavy=w>>24;
  for(int left=0;left<256;left++)for(int right=0;right<256;right++){
   if(left&right&nearHeavy&far)continue;
   int n=std::popcount(unsigned(left))+std::popcount(unsigned(right));
   int a=4095^(joinEdges[left]&N[0]),b=4095^(joinEdges[right]&N[1]);
   for(int size=maximum[a];size>=0&&n+size+maximum[b]>=c-1;size--)
    for(int x:horizontal[a][size]){
     int available=b&~(x&forbid);
     assert(n+size+maximum[available]<=c);
     for(int d=0;d<=1;d++){
      int need=c-d-n-size;if(need<0||need>maximum[available])continue;
      for(int y:horizontal[available][need]){
       L word=L(left+256*right)<<24;
       for(int k=0;k<3;k++)word|=L(((x>>(4*k))&15)|(((y>>(4*k))&15)<<4))<<(8*k);
       got[d].push_back(word);
      }
     }
    }
  }
  std::cout<<w<<" "<<h<<" "<<c;
  for(int d=0;d<2;d++){
   std::vector<L> baseline;for(auto&g:expect[d])baseline.insert(baseline.end(),g.ws.begin(),g.ws.end());
   std::sort(baseline.begin(),baseline.end());std::sort(got[d].begin(),got[d].end());
   assert(baseline==got[d] && !baseline.empty() && std::adjacent_find(baseline.begin(),baseline.end())==baseline.end());
   assert(physical(w,h,baseline.front())&&physical(w,h,baseline.back())&&std::popcount(baseline.front())==c-d);
   std::cout<<" "<<baseline.size();
  }
  assert(!physical(w,h,full));std::cout<<"\n";
 }
}
