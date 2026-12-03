#include <bits/stdc++.h>
using namespace std;using W=uint64_t;
int stabilizer(W h){
 int a=0;array<int,6>p={0,1,2,3,4,5};
 do{
   bool ok=true;
   for(W s=h;s;s&=s-1){
     int x=countr_zero(s),y=0;for(int k=0;k<6;k++)y|=(x>>p[k]&1)<<k;
     if(!(h>>y&1)){ok=false;break;}
   }
   if(ok)a++;
 }while(next_permutation(p.begin(),p.end()));
 return a;
}
int main(){
 W h;
 while(cin>>h){
   int score=0;W mult[2]={},spin=0;
   for(int p=0;p<2;p++){
     W holes=0,outer=0,touch[64]={},sign[64]={};
     for(int x=0;x<64;++x){
        int a=popcount(unsigned(x))%2;
        if((h>>x&1)&&a==p)holes|=1ull<<x;
        else if(!(h>>x&1)&&a!=p)outer|=1ull<<x;
     }
     for(W t=outer;t;t&=t-1){
        int x=countr_zero(t);
        for(int j=1;j<64;j*=2){
           W b=1ull<<(x^j);
           if(holes&b){
             touch[x]|=b;if(popcount(unsigned(x&(j-1)))&1)sign[x]|=b;
           }
        }
     }
     int best=-1;W first=0;
     for(W y=holes;;y=(y-1)&holes){
        W w=y;int s=0,free=0;
        for(W t=outer;t;t&=t-1){
           int x=countr_zero(t);
           int field=2*popcount((y^sign[x])&touch[x])-popcount(touch[x]);
           s+=abs(field);free+=!field;
           w|=W(field>0)<<x;
        }
        if(s>best){best=s;first=w;mult[p]=0;}
        if(s==best)mult[p]+=1ull<<free;
        if(!y)break;
     }
     score+=best;spin|=first;
   }
   assert(score<=56&&score%2==0);
   cout<<h<<" "<<score<<" "<<mult[0]<<" "<<mult[1]<<" "<<spin<<" "<<(score==56?stabilizer(h):0)<<"\n";
 }
}
