#include "base.h"
template<class Fn>void choose(Edges&G,M alive,int n, M fixed,Fn f){
 if(!n){f(fixed);return;}
 if(popcount(alive)<n)return;
 if(!G.enough(alive,n))return;
 int k=-1,m=-1;for(M t=alive;t;t&=t-1){
   int x=countr_zero(t),p=popcount(G.adj[x]&alive);
   if(p>m)k=x,m=p;
 }
 M s=1u<<k;
 choose(G,alive&~s&~G.adj[k],n-1,fixed|s,f);
 choose(G,alive&~s,n,fixed,f);
}


