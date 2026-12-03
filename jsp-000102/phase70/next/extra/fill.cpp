#include "common.h"
using B=__uint128_t;
B encode(G g){B a=0;for(int r=0;r<5;r++)a|=B(g[r])<<(16*r);return a;}
G decode(B k){G a;for(int r=0;r<5;r++)a[r]=k>>(16*r);return a;}
B edge(int x,int d){return B(1)<<(16*d+del(x,d));}
B mask=(B(1)<<80)-1;
vector<B> faces,stars(32);
int count(B v){return __builtin_popcountll(v)+__builtin_popcountll(v>>64);}
struct Search{
    B given;long pass=0,slips=0;
    set<B> results;
    bool admits(B word,int rem){
      B a=word;
      S b=spec(decode(given))+spec(decode(a));
      int s=0;
      for(int k=0;k<5;k++){
          int c=b[k]-16;if(c<3)return false;
          s+=c-!(c&1);
      }
      if(s<25)return false;
      if(rem<0)abort();
      for(auto f:faces){
        if((f&a)!=f)continue;
        if(!rem)return false;
        for(auto x=f;x;x&=x-1)admits(a^(x&-x),rem-1);
        return false;
      }
      if(!rem)results.insert(a);
      else{
         B drop=a;
         for(int i=0;i<5;i++)if(!(b[i]&1)){drop &= B(65535)<<(16*i);break;}
         for(auto x=drop;x;x&=x-1)admits(a^(x&-x),rem-1);
      }
      return true;
    }
    void visit(int p,B partial,int left){
       if(count(partial)+5*left<25)return;
       if(!left){
          pass++;
          if(admits((mask^given)|partial,count(partial)-25))slips++;
          return;
       }
       for(int i=p;i<=32-left;i++)visit(i+1,partial|(given&stars[i]),left-1);
    }
};
int main(int argc,char**argv){
 for(int x=0;x<32;x++)for(int i=0;i<5;i++){
    stars[x]|=edge(x,i);
    for(int j=0;j<i;j++)if(!(x>>i&1)&&!(x>>j&1))faces.push_back(edge(x,i)|edge(x,j)|edge(x^(1<<i),j)|edge(x^(1<<j),i));
 }
 int idx=-1;
 for(int n;cin>>n;){
    G g;for(auto&k:g)cin>>k;
    idx++;
    if(argc>1&&idx%atoi(argv[1]))continue;
    Search z{encode(g)};
    z.visit(0,0,7);
    for(auto e:z.results){
       cout<<idx<<" "<<n;
       for(auto i:decode(e))cout<<" "<<i;
       cout<<"\n";
    }
 }
}
