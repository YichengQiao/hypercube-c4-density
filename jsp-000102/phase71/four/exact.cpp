#define COARSE_ONLY
#include "coarse.cpp"
#undef main
M base=(1u<<0)|(1u<<15)|(1u<<22)|(1u<<25);
vector<iso> all;map<M,vector<int>> ops;
struct V6{
  array<M,6>e={};
  V6(const Key&key){auto [a,b,w]=key;
     for(int d=0;d<5;d++)e[d]=M(a[d])|(M(b[d])<<16);e[5]=~w;}
  V6(){}
  V6 operator&(V6 b){V6 x;for(int j=0;j<6;j++)x.e[j]=e[j]&b.e[j];return x;}
  int matching(){
     G6 g;
     for(int d=0;d<6;d++)for(M w=e[d];w;w&=w-1){
       int x=ins(countr_zero(w),d);g.add(x,x^(1<<d));}
     return g.match();
  }
};
int main(){
 V p={0,1,2,3,4};
 do{for(int t=0;t<32;t++){
       iso a(p,t);
       unsigned m=0;for(M r=base;r;r&=r-1){int y=countr_zero(r)^t,x=0;for(int d=0;d<5;d++)x|=((y>>p[d])&1)<<d;m|=1u<<x;}
       ops[m].push_back(all.size());all.push_back(a);
    }}while(next_permutation(p.begin(),p.end()));
 int n;cin>>n;vector<V6> roots(2*n);for(int i=0;i<n;i++){
      G x,y;for(auto&v:x)cin>>v;for(auto&v:y)cin>>v;
      roots[n+i]=V6({x,y,base});
 }
 for(int i=n-1;i>0;i--)roots[i]=roots[2*i]&roots[2*i+1];
 map<Key,vector<array<int,3>>> canon;
 M u,h;int m=0;while(cin>>u>>h){
    G a,b;for(auto &v:a)cin>>v;for(auto&v:b)cin>>v;string rest;getline(cin,rest);
    int code=-1,swap0=-1;Key best;
    for(int t:ops[h]){
       auto &p=all[t];G x=p.move(a),y=p.move(b);int s=x>y;if(s)swap(x,y);Key k={x,y,translate(p,u)};
       if(code==-1||best>k)best=k,code=t,swap0=s;
    }
    assert(code>=0);canon[best].push_back({m++,code,swap0});
 }
 cerr<<"keys "<<canon.size()<<endl;
 long steps=0,total=0,found=0;
 for(auto &[key,maps]:canon){
     auto [x,y,u]=key;int lim=size5(x)+size5(y)-82;
     V6 c(key);
     auto go=[&](auto&self,int i)->void{
        steps++;int nmatch=(c&roots[i]).matching();
        if(nmatch>lim)return;
        if(i>=n){
          found++;for(auto &q:maps){
            for(int v:q)cout<<v<<" ";cout<<i-n<<" "<<nmatch<<"\n";total++;}
        }else{self(self,2*i);self(self,2*i+1);}
     };go(go,1);
 }
 cerr<<steps<<" "<<found<<" "<<total<<endl;
}

