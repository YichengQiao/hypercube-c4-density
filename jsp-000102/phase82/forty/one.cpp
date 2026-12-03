#define main previous_main
#include "../../phase80/facet/rectangle.cpp"
#undef main
vector<Graph> all;
vector<G> patterns;
void one(){
 vector<U>sq;U in=0;
 auto bit=[](int x,int d){return 1u<<(d*8+slot(x,d));};
 for(int d=0;d<4;d++){in|=bit(0,d);
 for(int j=0;j<d;j++)for(int x=0;x<16;x++)if(!(x&(1<<j|1<<d)))
 sq.push_back(bit(x,d)|bit(x^(1<<j),d)|bit(x,j)|bit(x^(1<<d),j));}
 auto go=[&](auto&self,U a,U b,U free)->void{
    U opt=free;
    for(U f:sq){
       bool x=(f&(a|free))==f,y=(f&(b|free))==f;
       if(!x&&!y)continue;
       U z=f&free;
       if(!z)return;
       if(!(z&(z-1))){
          if(x&&y)return;
          if(!x)self(self,a|z,b,free^z);else self(self,a,b|z,free^z);
          return;
       }
       if(popcount(z)<popcount(opt))opt=z;
    }
    if(!free){
       G g;for(int k=0;k<4;k++)g[k]=((a>>(8*k))&255)|(((b>>(8*k))&255)<<8);
       g[4]=65534;all.push_back(graph(g));patterns.push_back(g);return;
    }
    U z=opt&-opt;self(self,a|z,b,free^z);self(self,a,b|z,free^z);
 };
 go(go,in,in,~in);
}
#ifndef FULL
int main(int ac,char**av){
 setup();one();cout<<"one "<<all.size()<<endl;
 vector<int>v;for(int i:where)if(nh[i]==4)v.push_back(i);
 for(int b=0;b<(ac>1?atoi(av[1]):int(v.size()));b++){
    long n[6]={};
    for(int x=0;x<16;x++){
       auto z=graph(ops[x].apply(obs[v[b]]));
       for(auto&t:all){int q=bound(z,t);assert(q>=16&&q<=21);++n[q-16];}
    }
    cout<<b;for(auto t:n)cout<<" "<<t;cout<<endl;
 }
}
#endif
