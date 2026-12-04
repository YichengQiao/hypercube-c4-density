#include "frame.hpp"
int value(int a,int b){
  int d=popcount(unsigned((a/8^b/8)&~((1<<(a%8))|(1<<(b%8)))));
  if(a%8==b%8)return d==2;
  return d==1?2:!d;
}
#include "inspect.hpp"
int main(int argc,char**argv){Inspect prep;int skip=argc>1?atoi(argv[1]):1;
  ios::sync_with_stdio(false);cin.tie(nullptr);
  int id,l;
  int cnt[21]{},ex[31]{};
  while(cin>>id>>l){
     int e[5],s=0,r[5]{};
     for(auto&x:e)cin>>x;
     for(int i=0;i<5;i++)for(int j=0;j<i;j++){
        int k=value(e[i],e[j]);
        s+=k;r[i]+=k;r[j]+=k;
     }
     cnt[s]++;
     if(id%skip||s<8)continue;
     for(int x=0;x<256;x++)for(int j=0;j<8;j++)if(!(x>>j&1)){
        int f=edge(x,j);if(find(e,e+5,f)!=e+5)continue;
        int d=0,h=100;
        for(int i=0;i<5;i++){
          int k=value(e[i],f); d+=k;h=min(h,k+r[i]);
        }
        if(d<=h&&s+d>=11){ex[s+d]++;prep.run(e,f);}
     }
  }
  prep.summary();for(auto&x:cnt)cerr<<x<<" ";cerr<<endl;
  for(auto&x:ex)cerr<<x<<" ";cerr<<endl;
}

