#include<bits/stdc++.h>
using namespace std;
using W=uint64_t;using Word=array<W,7>;
int par(int x){return popcount(unsigned(x))%2;}
int site(int i){return 2*i+par(i);}
// Relabel a 64-bit set of vertices by XOR in one coordinate.
W roll(W a,int d){
 if(!d)return a;
 int s=(1<<d)/2;
 constexpr W mask[]={0,0x5555555555555555ull,0x3333333333333333ull,0x0f0f0f0f0f0f0f0full,
       0x00ff00ff00ff00ffull,0x0000ffff0000ffffull,0x00000000ffffffffull};
 return ((a&mask[d])<<s)|((a&~mask[d])>>s);
}
template<int...order>
int collect(const Word&x,const Word&y){
 W left=0,right=0;
 auto step=[&](int j){
     W e=x[j]&y[j]&~(left|roll(right,j));
     left|=e;right|=roll(e,j);
 };
 (step(order),...);
 return popcount(right);
}
void check(const Word&g,const Word&h,int goal){
 // Breadth-first augmentations. A final disjoint edge certificate
 // suffices regardless of how it was obtained.
 int parent[128],partner[128];fill(partner,partner+128,-1);
 for(int i=0;i<64;i++){
   int k=site(i);
   queue<int>q;q.push(k);
   fill(parent,parent+128,-1);parent[k]=k;
   int end=-1;
   while(!q.empty()&&end<0){
     int x=q.front();q.pop();
     for(int d=0;d<7;d++)if((g[d]&h[d])>>(x/2)&1){
        int y=x^(1<<d);if(parent[y]!=-1)continue;
        parent[y]=x;
        if(partner[y]<0){end=y;break;}
        parent[partner[y]]=y;q.push(partner[y]);
     }
   }
   while(end>=0){
     int x=parent[end],old=partner[x];partner[end]=x;partner[x]=end;end=old;
   }
 }
 int n=0;
 for(int i=0;i<64;i++){
    int x=site(i),y=partner[x];
    if(y<0)continue;
    int d=countr_zero(unsigned(x^y));
    assert(d<7&&y==(x^(1<<d))&&partner[y]==x&&((g[d]&h[d])>>i&1));
    n++;
 }
 assert(n>=goal);
}
int main(){
 int n;cin>>n;vector<Word>gs(n);vector<int>sz(n);
 for(int j=0;j<n;j++)for(auto&w:gs[j]){cin>>w;sz[j]+=popcount(w);}
 assert(cin);
 long total=0,slow=0;
 for(int i=0;i<n;i++){
    Word g=gs[i];int p[7]={0,1,2,3,4,5,6};
    do{
       int perm[128]={};
       for(int x=1;x<128;x++)perm[x]=perm[x&(x-1)]|(1<<p[countr_zero(unsigned(x))]);
       Word h{};
       for(int d=0;d<7;d++)for(W v=g[d];v;v&=v-1){
          constexpr W one=1;
          h[p[d]]|=one<<(perm[site(countr_zero(v))]>>1);
       }
       // Walk all translations using the reflected binary Gray code.
       for(int k=0;k<128;k++){
          if(k){
             int m=countr_zero(unsigned(k));
             // The endpoint on the even side is exchanged on each step.
             for(int d=0;d<7;d++)h[d]=roll(roll(h[d],d),m);
          }
          for(int j=i;j<n;j++){
             total++;
             int target=sz[i]+sz[j]+128-682;
             if(collect<1,5,6,0,3,2,4>(h,gs[j])>=target)continue;
             if(collect<4,3,2,1,0,6,5>(h,gs[j])>=target)continue;
             slow++;check(h,gs[j],target);
          }
       }
    }while(next_permutation(p,p+7));
 }
 cout<<total<<" "<<slow<<endl;
}
