#define main previous_main
#include "rectangle.cpp"
#undef main
// Generate designated h=13,14 charts at one below D.
set<G> small;
set<U> seen;
void lessChart(U h){
 if(seen.count(h))return;
 vector<int>stab;for(int k=0;k<768;k++){
    G g{};g[4]=h;U x=ops[k].apply(g)[4];seen.insert(x);
    if(x==h)stab.push_back(k);
 }
 vector<U>sq;U in=0;
 auto bit=[](int x,int d){return 1u<<(d*8+slot(x,d));};
 for(int d=0;d<4;d++){
    for(U w=h;w;w&=w-1)in|=bit(countr_zero(w),d);
    for(int j=0;j<d;j++)for(int x=0;x<16;x++)if(!(x&(1<<j|1<<d)))
      sq.push_back(bit(x,d)|bit(x^(1<<j),d)|bit(x,j)|bit(x^(1<<d),j));
 }
 int want=popcount(h)==3?41:39;
 auto color=[&](auto&self,U a,U b,U free)->void{
    U opt=0;int m=5;int force=0;
    for(U f:sq){
       bool x=(f&(a|free))==f,y=(f&(b|free))==f;
       if(!x&&!y)continue;
       U z=f&free;int t=popcount(z);if(!t)return;
       if(t==1&&x&&y)return;
       if(t<m){m=t;opt=z;force=t==1?(x?2:1):0;}
    }
    if(!free){
       G g;for(int k=0;k<4;k++)g[k]=((a>>(8*k))&255)|(((b>>(8*k))&255)<<8);
       g[4]=~h;
       for(int i:stab)if(ops[i].apply(g)<g)return;
       small.insert(g);return;
    }
    U z=opt?opt:free;z&=-z;
    if(force!=2)self(self,a|z,b,free^z);
    if(force!=1)self(self,a,b|z,free^z);
 };
 auto choose=[&](auto&self,int cost,int pos,U both,U one)->void{
   if(cost==0){color(color,both,both,one);return;}
   for(int i=pos;i<32;i++){
       U q=1u<<i;
       if(q&both){
           self(self,cost-1,i+1,both^q,one|q);
           if(cost>=2)self(self,cost-2,i+1,both^q,one);
       }else self(self,cost-1,i+1,both,one^q);
   }
 };
 int extra=32+popcount(in)-want;
 if(extra>=0)choose(choose,extra,0,in,~in);
}
int main(int ac,char**av){
 setup();
 for(int h=1;h<65536;h++)if(popcount(U(h))==2||popcount(U(h))==3)lessChart(h);
 ifstream f(av[1]);G r;
 while(f>>r[0]){
    for(int i=1;i<5;i++)f>>r[i];
    auto q=spec(r);if(accumulate(q.begin(),q.end(),0)!=55)continue;
    for(int d=0;d<5;d++)if(q[d]==12){
      V p{0,1,2,3,4};swap(p[d],p[4]);G g=Move(p,0).apply(r),best=g;
      for(auto&m:ops)best=min(best,m.apply(g));
      small.insert(best);
    }
 }
 map<V,int>cnt;
 for(G g:small){
    V q=spec(g);sort(q.begin(),q.end()-1);cnt[q]++;
    cout.write((char*)g.data(),10);
 }
 for(auto&[q,n]:cnt){for(int v:q)cerr<<v<<" ";cerr<<n<<endl;}
 cerr<<small.size()<<endl;
}

