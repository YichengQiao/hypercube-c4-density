// Enumerate all prism words of weight at least 101 by covering overfilled squares.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;
int e[32][5];vector<array<int,4>>faces;
using Word=array<uint8_t,80>;
long leaves=0,calls=0,graphs=0,weighted=0;
long color(const Word&w){
 int id[80],slots=0;
 for(int s=0;s<80;s++)id[s]=2*s;
 vector<array<int,4>>req;
 for(auto f:faces)if(none_of(f.begin(),f.end(),[&](int i){return !w[i];}))req.push_back(f);
 struct Clause{int a[4],n=0;};vector<Clause>all;
 bool changed;
 do{
   changed=false;all.clear();
   for(auto f:req){
      Clause z;bool done=false;
      for(int i:f)if(w[i]==1){
        int k=id[i];bool duplicate=false;
        for(int j=0;j<z.n;j++){duplicate|=z.a[j]==k;done|=z.a[j]==(k^1);}
        if(!duplicate)z.a[z.n++]=k;
      }
      if(done)continue;
      if(z.n<2)return 0;
      if(z.n==2){
        int i=z.a[0],j=z.a[1];for(auto&u:id)if((u>>1)==(i>>1))u^=i^j^1;
        changed=true;
      }else all.push_back(z);
   }
 }while(changed);
 int rename[80];fill(rename,rename+80,-1);
 for(int i=0;i<80;i++)if(w[i]==1&&rename[id[i]>>1]<0)rename[id[i]>>1]=slots++;
 assert(slots>0&&slots<63);
 for(auto&z:all)for(int i=0;i<z.n;i++)z.a[i]=2*rename[z.a[i]>>1]+(z.a[i]&1);
 auto go=[&](auto &self,uint64_t seen,uint64_t plus)->long{
   int first=-1,best=5;
   for(auto z:all){
      int rem=0,wild=-1,m=0;
      for(int i=0;i<z.n;i++){
        int u=z.a[i],j=u>>1;
        if(seen>>j&1)m|=1<<((plus>>j^u)&1);
        else rem++,wild=u;
      }
      if(m==3)continue;
      if(rem==0)return 0;
      uint64_t b=1ull<<(wild>>1);
      if(rem==1)return self(self,seen|b,plus|(((wild^m)&1)?b:0));
      if(rem<best)best=rem,first=wild>>1;
   }
   if(first<0)return 1l<<(slots-popcount(seen));
   uint64_t b=1ull<<first;
   return self(self,seen|b,plus|b)+self(self,seen|b,plus);
 };
 return 2*go(go,1ull,0);
}
void dfs(Word w,Word locked,int mass,int lo=0){
 if(mass<103)return;
 calls++;
 for(auto f:faces){
   int s=0;for(int k:f)s+=w[k];
   if(s>6){
       if(mass-103<s-6)return;
       for(int k:f)if(w[k]&&!locked[k]){
           --w[k];dfs(w,locked,mass-1);++w[k];locked[k]=1;
       }
       return;
   }
 }
 if(mass==103){leaves++;graphs+=color(w);return;}
 for(int i=lo;i<80;i++)if(w[i]&&!locked[i]){
   --w[i];dfs(w,locked,mass-1,i);++w[i];
 }
}
int main(){
 vector<pair<int,int>>slots;
 for(int x=0;x<32;x++)for(int d=0;d<5;d++)if(!(x>>d&1)){
    int y=x+(1<<d);e[x][d]=e[y][d]=slots.size();slots.push_back({x,y});
 }
 for(int x=0;x<32;x++)for(int d=0;d<5;d++)for(int t=0;t<d;t++)if(!(x&((1<<d)|(1<<t))))faces.push_back({e[x][d],e[x][t],e[x^(1<<d)][t],e[x^(1<<t)][d]});
 assert(slots.size()==80&&faces.size()==80);
 unordered_set<U>visited;int n=0;
 auto one=[&](U h){
     assert(popcount(h)==6&&!visited.count(h));++n;
     long start=visited.size();int p[5]={0,1,2,3,4};
     do{
        vector<U>a;
        for(U v=h;v;v&=v-1){U x=countr_zero(v),y=0;for(int i=0;i<5;i++)if(x>>i&1)y|=1u<<p[i];a.push_back(y);}
        for(U t=0;t<32;t++){U k=0;for(U x:a)k|=1u<<(t^x);visited.insert(k);}
     }while(next_permutation(p,p+5));
     Word w;int mass=0;
     for(int i=0;i<80;i++){auto [x,y]=slots[i];mass+=w[i]=1+((h>>x|h>>y)&1);}
     auto last=graphs;dfs(w,Word{},mass);
     long orbit=visited.size()-start;
     weighted+=(graphs-last)*orbit;
     cout<<h<<" "<<orbit<<" "<<(graphs-last)<<"\n";
 };
 U h;while(cin>>h)one(h); // Arrange these orientations first for exact comparison.
 for(uint64_t k=63;k<1ull<<32;){if(!visited.count(k))one(U(k));auto bit=k&-k,q=k+bit;k=q+((q^k)/bit>>2);}
 cerr<<visited.size()<<" "<<n<<" "<<leaves<<" "<<calls<<" "<<graphs<<" "<<weighted<<endl;
 assert(visited.size()==906192);
}
