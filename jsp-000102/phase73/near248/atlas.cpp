#include<bits/stdc++.h>
using namespace std;
using W=uint64_t;
using Q=array<int,6>;
inline W bit(int i){return 1ull<<i;}
inline int parity(int k){return popcount(unsigned(k))&1;}
int main(){
 W h;int targetK,qty,n;map<int,int>hist;
 while(cin>>h>>targetK>>qty>>n){
  set<Q> allowed,occurred;
  while(n--){Q w;for(int&v:w)cin>>v;allowed.insert(w);}
  vector<Q>fix;Q a{0,1,2,3,4,5};
  do{
    W z=0;
    for(W u=h;u;u&=u-1){
      int x=countr_zero(u),y=0;for(int i=0;i<6;i++)y|=(x>>a[i]&1)<<i;
      z|=bit(y);
    }
    if(z==h)fix.push_back(a);
  }while(next_permutation(a.begin(),a.end()));
  // Orbits of component flips give precisely the gauges with identical slot counts.
  W done=0;vector<W> c;int label[64];
  while(~done){
    W v=bit(countr_zero(~done)),todo=v;
    while(todo){
      int x=countr_zero(todo);todo^=bit(x);label[x]=c.size();
      for(int j=1;j<64;j*=2){
         int y=x^j;
         if((((h>>x)^(h>>y))&1)&&!(v&bit(y)))v|=bit(y),todo|=bit(y);
      }
    }
    done|=v;c.push_back(v);
  }
  int K=c.size();assert(K==targetK);
  W anchors=0;for(W x:c)anchors|=bit(countr_zero(x&h?x&h:x));
  vector<W> variants[2];int scores=0;
  for(int shore=0;shore<2;shore++){
    W inside=0,outside=0;
    for(int x=0;x<64;x++){
      if((h&bit(x))&&parity(x)==shore)inside|=bit(x);
      if(!(h&bit(x))&&parity(x)!=shore)outside|=bit(x);
    }
    W free=inside&~anchors;
    vector<pair<W,W>>wins;int best=-1;
    for(W u=free;;u=(u-1)&free){
       int value=0;W extra=0,tie=0;
       for(W q=outside;q;q&=q-1){
         int i=countr_zero(q),gain=0;
         for(int j=1;j<64;j*=2)if(inside&bit(i^j))
           gain+=(bool(u&bit(i^j))^bool(parity(i&(j-1)))) ? 1:-1;
         value+=abs(gain);
         if(gain>0)extra|=bit(i);
         if(!gain)tie|=bit(i);
       }
       if(value>best)wins.clear(),best=value;
       if(value==best)wins.push_back({u|extra,tie&~anchors});
       if(!u)break;
    }
    scores+=best;
    for(auto [w,t]:wins)for(W it=t;;it=(it-1)&t){variants[shore].push_back(w|it);if(!it)break;}
  }
  assert(scores==56&&variants[0].size()*variants[1].size()==qty);
  set<W> words;
  for(W x:variants[0])for(W y:variants[1]){
     W sp=x|y;assert(!(x&y)&&!(anchors&sp)&&words.insert(sp).second);
     Q quota={};int cxy[1024]={};assert(K<=10);
     for(int i=0;i<64;i++)for(int d=0;d<6;d++)if(!(i>>d&1)){
       int j=i^(1<<d);
       int low=int((((sp>>i)^(sp>>j))&1)==unsigned(parity(i&((1<<d)-1))));
       if(((h>>i)^(h>>j))&1)quota[d]+=2*low;
       else{quota[d]++; cxy[(1<<label[i])^(1<<label[j])]+=2*low-1;}
     }
     auto val=quota;
     for(auto&p:fix){Q t;for(int k=0;k<6;k++)t[k]=quota[p[k]];val=min(val,t);}
     assert(allowed.count(val));occurred.insert(val);
     for(int d=0;d<K;d++)for(int k=0;k<(1<<K);k++)if(!(k>>d&1)){
        int x=cxy[k],y=cxy[k^(1<<d)];
        cxy[k]=x+y;cxy[k^(1<<d)]=x-y;
     }
     for(int k=0;k<(1<<(K-1));k++){
        assert(cxy[k]%2==0);int low=124+cxy[k]/2;
        assert(low>=116&&low<=132);
        hist[low]++;
     }
  }
  cout<<h<<' '<<occurred.size();for(W w:words)cout<<' '<<w;cout<<'\n';
 }
 for(auto [a,b]:hist)cerr<<a<<' '<<b<<'\n';
}
