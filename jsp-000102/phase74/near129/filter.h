struct Stage {
  G raw; Adj next; G q;
  Stage(G r,Adj a):raw(r),next(a),q{} {
    for(int i=0;i<32;i++)for(int d=0;d<6;d++) if((a[i]>>((i^(1<<d))&31))&1)q[d]|=1u<<i;
  }
};
template<int d> unsigned flip(unsigned x){
    if constexpr(d==5)return x;
    else{constexpr int k=1<<d;constexpr unsigned m=~0u/((1u<<k)+1);
      return ((x & m)<<k)|((x>>k)&m);}
}
template<int d> void take(unsigned &x,unsigned &y,const G&g){
    unsigned e=g[d]&x&flip<d>(y);x^=e;y^=flip<d>(e);
}
template<int ...d> bool excess(const G&g){
    unsigned x=~0u,y=x;(take<d>(x,y,g),...);return popcount(x)<5;
}
bool impossible(const Stage&a,const Stage&b){
    G g;for(int i=0;i<6;i++)g[i]=a.q[i]&b.q[i];
    return excess<5,0,1,2,3,4>(g)||excess<3,2,1,5,4,0>(g)||
           excess<1,4,0,3,2,5>(g)||excess<4,3,1,0,5,2>(g);
}
