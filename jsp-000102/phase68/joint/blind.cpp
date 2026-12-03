// A second enumeration with *no canonical representatives for either half*.
// A fixed order of the remaining five edge totals costs no generality when both masks
// run through every labelled word. All nonempty proper subsets of up to four axes
// are evaluated on survivors. The Q4 cut across the distinguished bit is prepacked.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <set>
#include <vector>
using U=uint32_t;using W=uint64_t;
using D=std::array<int,6>;
int c[5][65536];
std::vector<std::vector<int>> cells[64];std::vector<int> four,rest;
int projection(W m,const std::vector<int>& xs){int acc=0,j=0;for(int x:xs)acc|=(m>>x&1)<<j++;return acc;}
struct Half{U w;int upper;std::array<int,5> straight;std::array<unsigned char,40> across;};
std::vector<Half> layers[8];
void pick(int last,int left,U word,int n){
 if(left){for(int i=last;i<=32-left;i++)pick(i+1,left-1,word|(U(1)<<i),n);return;}
 Half H{};H.w=word;int total=0;
 for(int j=0;j<5;j++){
     auto& parts=cells[31^(1<<j)];
     H.straight[j]=c[4][projection(word,parts[0])]+c[4][projection(word,parts[1])];
     total+=H.straight[j];
 }
 H.upper=std::min({total/4,80+5*n,(n<=6?98:100)+n});
 if(H.upper+(n==4?107:n==5?104:n==6?102:100)<205)return;
 int pos=0;
 for(int m:four)for(auto& part:cells[m^32])if(part[0]<32)
    H.across[pos++]=projection(word,part);
 assert(pos==40);layers[n].push_back(H);
}
struct Target{
  D goal;std::array<int,64> req;int five;W starts=0;std::set<W> expected,found;
};
W shift(W word,const std::array<int,32>& p,int t){
  W ans=0;while(word){int x=std::countr_zero(word);ans|=W(1)<<((p[x%32]^t)+(x&32));word&=word-1;}return ans;
}
int main(){
 for(int d=1;d<=4;d++)for(int j=0;j<(1<<(1<<d));j++)if(scanf("%d",c[d]+j)!=1)return 2;
 for(int m=1;m<64;m++)if(std::popcount(unsigned(m))<=4){
   for(int x=0;x<64;x++)if(!(x&m)){std::vector<int> list;for(int v=0;v<64;v++)if((v&~m)==x)list.push_back(v);cells[m].push_back(list);}
   if((m&32)&&std::popcount(unsigned(m))==4)four.push_back(m);else rest.push_back(m);
 }
 for(int k=4;k<=7;k++){
    pick(0,k,0,k);
    std::sort(layers[k].begin(),layers[k].end(),[](const Half&a,const Half&b){return a.upper>b.upper;});
 }
 int n;if(scanf("%d",&n)!=1)return 2;std::vector<Target>T(n);
 for(auto& t:T){
     for(auto& a:t.goal)if(scanf("%d",&a)!=1)return 2;
     std::sort(t.goal.begin(),t.goal.end(),std::greater<int>());
     t.req={};for(int m=1;m<64;m++)for(int j=0;j<6;j++)if(m>>j&1)t.req[m]+=t.goal[j];
     t.five=t.req[31];assert(t.five>=205);
 }
 int ne;if(scanf("%d",&ne)!=1)return 2;
 for(int r=0;r<ne;r++){
    int target;unsigned long long w;D e;if(scanf("%d%llu",&target,&w)!=2)return 2;
    for(int &b:e)if(scanf("%d",&b)!=1)return 2;auto& t=T[target];
    std::array<int,5> p{0,1,2,3,4};
    do{
       bool ok=true;for(int i=0;i<5;i++)if(e[i]!=t.goal[p[i]])ok=false;
       if(!ok)continue;
       std::array<int,32> img{};
       for(int v=0;v<32;v++)for(int j=0;j<5;j++)if(v>>j&1)img[v]|=1<<p[j];
       for(int b=0;b<32;b++)t.expected.insert(shift(w,img,b));
    }while(std::next_permutation(p.begin(),p.end()));
 }
 for(auto& t:T){
    for(int k:{4,5})for(auto& a:layers[k])for(auto& b:layers[11-k]){
       if(a.upper+b.upper<t.five)break;t.starts++;
       bool ok=true;for(int j=0;j<5;j++)if(a.straight[j]+b.straight[j]<t.req[31^(1<<j)]){ok=false;break;}
       if(!ok)continue;
       for(int j=0;j<10;j++){
           int score=0;for(int bcol=4*j;bcol<4*j+4;bcol++)score+=c[4][a.across[bcol]+256*b.across[bcol]];
           if(score<t.req[four[j]]){ok=false;break;}
       }
       if(!ok)continue;
       W w=a.w|(W(b.w)<<32);
       for(int m:rest){
         if(std::popcount(unsigned(m))==4)continue;
         int s=0;for(auto& xs:cells[m])s+=c[std::popcount(unsigned(m))][projection(w,xs)];
         if(s<t.req[m]){ok=false;break;}
       }
       if(ok)t.found.insert(w);
    }
    printf("%llu %zu %zu\n",(unsigned long long)t.starts,t.found.size(),t.expected.size());fflush(stdout);
    if(t.found!=t.expected)return 3;
 }
}

