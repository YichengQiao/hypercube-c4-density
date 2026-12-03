#include <immintrin.h>
using G=array<U,6>;
struct Perm{int img[80];};
vector<Perm> stab,autos;
using Stats=array<long,4>;map<Quota,Stats> tally;
vector<pair<int,int>> endpoints;
int coord[80];int first=-1;U bit[80],holes;long mass_closed=0;
U maskrow[6][6];
void setup(vector<pair<int,int>>v){
 endpoints=v;
 for(int i=0;i<80;i++){
   int x=v[i].first,j=countr_zero(U(x^v[i].second));coord[i]=j;
   bit[i]=1u<<_pext_u32(x,31^(1<<j));assert(j==dir[i]);
 }
 for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(i!=j)for(int a=0;a<32;a++)
    if(!((_pdep_u32(a,63^(1<<i))>>j)&1))maskrow[i][j]|=1u<<a;
}
void remember(U h,int *p,int z){
 holes=h;Perm r;
 for(int i=0;i<80;i++){
   int y=z,x=endpoints[i].first;
   for(int j=0;j<5;j++)if(x>>j&1)y^=1<<p[j];
   r.img[i]=e[y][p[coord[i]]];
 }
 stab.push_back(r);
}
bool representative(Word w){
 autos.clear();first=-1;
 for(int i=0;i<80;i++)if(w[i]==1){first=i;break;}
 assert(first!=-1);
 for(Perm&u:stab){
   int sign=0;
   for(int i=0;i<80&&!sign;i++)sign=int(w[u.img[i]])-w[i];
   if(sign<0)return false;
   if(!sign)autos.push_back(u);
 }
 assert(autos.size()&&autos.size()<=stab.size());
 return true;
}
bool closed(G v){
 G ban=v;
 for(int d=0;d<5;d++){
    for(int k=0;k<6;k++)if(k!=d){
       U x=maskrow[d][k],y=maskrow[k][d];
       U a=_pext_u32(v[d],x),b=_pext_u32(v[d],~x);
       U both=_pext_u32(v[k],y)&_pext_u32(v[k],~y);
       assert(!(a&b&both));
       ban[d]|=_pdep_u32(b&both,x)|_pdep_u32(a&both,~x);
    }
    if(~ban[d])return false;
 }
 return true;
}
bool left(G g,int k){return (g[coord[k]]&bit[k])!=0;}
void finish(Word w,int*id,int*rename,int slots,uint64_t seen,uint64_t plus){
 uint64_t free=((1ull<<slots)-1)&~seen,a=free;
 while(true){
    auto value=[&](int i){return (id[i]^(uint64_t(plus|a)>>rename[id[i]>>1]))&1;};
    int rev=value(first);
    G g{};g[5]=~holes;
    for(int i=0;i<80;i++){
       if(w[i]==2)g[coord[i]]|=bit[i]|(bit[i]<<16);
       if(w[i]==1)g[coord[i]]|=bit[i]<<(16*(rev^value(i)));
    }
    assert(left(g,first));int aut=1;
    for(int j=1;j<autos.size();j++){
       auto &p=autos[j];int sign=0;bool flip=!left(g,p.img[first]);
       for(int i=0;i<80&&!sign;i++)if(w[i]==1)
          sign=int(left(g,p.img[i])^flip)-int(left(g,i));
       if(sign<0){aut=0;break;}if(!sign)aut++;
    }
    if(aut){
       assert(7680%aut==0);U m=7680/aut;
       bool is=closed(g);auto &r=tally[axis];r[is*2]++;r[is*2+1]+=m;
       if(is){cout.write((char*)&g,24).write((char*)&m,4);mass_closed+=m;}
    }
    if(!a)break;
    a=(a-1)&free;
 }
}
