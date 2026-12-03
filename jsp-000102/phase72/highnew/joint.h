using W=uint64_t;
struct Link{
 U adj[32]={};
 Link(G f,G g){for(int i=0;i<6;i++)for(U z=f[i]&g[i];z;z&=z-1){
    int k=countr_zero(z);adj[k]|=1u<<(k^((1<<i)>>1));
 }}
 W choose(W available)const{
    // vertices 0..31 even, 32..63 odd, lower bits x>>1.
    U L=available,R=available>>32,A=L,used;
    int mate[32];fill_n(mate,32,-1);
    auto aug=[&](auto& self,int k)->bool{
        while(adj[k]&R&~used){int j=countr_zero(adj[k]&R&~used);used|=1u<<j;
         if(mate[j]<0||self(self,mate[j])){mate[j]=k;return true;}}
        return false;
    };
    for(U s=L;s;s&=s-1){int k=countr_zero(s);used=0;if(aug(aug,k))A^=1u<<k;}
    int m=popcount(L)-popcount(A);
    U seen=A,T=R;while(A){
       int x=countr_zero(A);A&=A-1;
       for(U t=adj[x]&T;t;t&=t-1){
           int j=countr_zero(t);T^=1u<<j;assert(mate[j]>=0);
           U h=1u<<mate[j];if(!(h&seen)){A|=h;seen|=h;}
       }
    }
    W ans=W(seen)|(W(T)<<32);assert(popcount(ans)+m==popcount(available));
    return ans;
 }
};
int cases=0;
int check(G q,G p,G f,G g, W h){
   Link s[3]={{q,f},{p,g},{f,g}};
   int budget=100;
   auto go=[&](auto&self,array<W,3> v)->int{
      if(--budget<0)return 2;
      W a=s[0].choose(v[0]),b=s[1].choose(v[1]),c=s[2].choose(v[2]);
      if(popcount(a)+popcount(b)<85||popcount(c)<36)return 0;
      W overlap=a&b&c&h;
      if(!overlap){cerr<<"FOUND "<<a<<" "<<b<<" "<<c<<"\n";for(auto r:{q,p,f,g}){for(auto t:r)cerr<<t<<" ";cerr<<endl;}return 1;}
      W mask=overlap&-overlap;
      for(int i=0;i<3;i++){auto z=v;z[i]^=mask;int result=self(self,z);if(result)return result;}
      return 0;
   };
   return go(go,{~0ull,~0ull,~0ull});
}
