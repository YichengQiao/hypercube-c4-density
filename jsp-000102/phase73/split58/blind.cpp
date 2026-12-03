// Enumerate all prism words of weight at least 101 by covering overfilled squares.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;
int e[32][5];vector<array<int,4>>faces;
using Word=array<uint8_t,80>;
bool color(const Word&w,Word x){
 while(true){
   bool change=false;int first=-1;
   for(auto f:faces){
      int t=0,left=0,i=-1;
      for(int k:f){
          if(!w[k]){t=3;break;}
          if(w[k]==2)continue;
          if(x[k])t|=x[k];else ++left,i=k;
      }
      if(t==3)continue;
      if(left==0)return false;
      if(left==1){assert(t==1||t==2);x[i]=3-t;change=true;}
      else first=i;
   }
   if(change)continue;
   if(first<0)return true;
   x[first]=1;if(color(w,x))return true;
   x[first]=2;return color(w,x);
 }
}
long hits=0;set<Word> feasible;
void dfs(Word w,int mass,int lo=0){
 if(mass<101)return;
 for(auto f:faces){
   int s=0;for(int k:f)s+=w[k];
   if(s>6){
       if(mass-101<s-6)return;
       for(int k:f)if(w[k]){--w[k];dfs(w,mass-1);++w[k];}
       return;
   }
 }
 hits++;
 if(color(w,{})){assert(mass==101);feasible.insert(w);}
 if(mass==101)return;
 for(int i=lo;i<80;i++)if(w[i]){
      --w[i];dfs(w,mass-1,i);++w[i];
 }
}
int main(){
 vector<pair<int,int>>slots;
 for(int x=0;x<32;x++)for(int d=0;d<5;d++)if(!(x>>d&1)){
    int y=x+(1<<d);e[x][d]=e[y][d]=slots.size();slots.push_back({x,y});
 }
 for(int x=0;x<32;x++)for(int d=0;d<5;d++)for(int t=0;t<d;t++)if(!(x&((1<<d)|(1<<t))))faces.push_back({e[x][d],e[x][t],e[x^(1<<d)][t],e[x^(1<<t)][d]});
 assert(slots.size()==80&&faces.size()==80);
 set<U>visited;int n=0;
 auto one=[&](U h){
     assert(popcount(h)==5&&!visited.count(h));++n;
     int p[5]={0,1,2,3,4};
     do{
        vector<U>a;
        for(U v=h;v;v&=v-1){U x=countr_zero(v),y=0;for(int i=0;i<5;i++)if(x>>i&1)y|=1u<<p[i];a.push_back(y);}
        for(U t=0;t<32;t++){U k=0;for(U x:a)k|=1u<<(t^x);visited.insert(k);}
     }while(next_permutation(p,p+5));
     feasible.clear();Word w;int mass=0;
     for(int i=0;i<80;i++){auto [x,y]=slots[i];mass+=w[i]=1+((h>>x|h>>y)&1);}
     dfs(w,mass);
     for(auto q:feasible){cout<<h<<" ";for(auto u:q)cout<<int(u);cout<<"\n";}
 };
 U h;while(cin>>h)one(h); // Arrange these orientations first for exact comparison.
 for(uint64_t k=31;k<1ull<<32;){if(!visited.count(k))one(U(k));auto bit=k&-k,q=k+bit;k=q+((q^k)/bit>>2);}
 cerr<<visited.size()<<" "<<n<<" "<<hits<<endl;
 assert(visited.size()==201376);
}
