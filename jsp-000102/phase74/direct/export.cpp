#define main skip
#include "../../phase73/odd58/guard.cpp"
#undef main
#define STEP 1
#include "../../phase73/near247/export.hpp"
int main(int ac,char**av){
 ifstream src(av[1],ios::binary);vector<G>ls(421);src.seekg(-421*24,ios::end);auto stop=src.tellg();
 src.read((char*)ls.data(),421*24);assert(src);src.seekg(0);
 vector<uint16_t>sub;long n=0,pairs=0;map<V,long>hist;
 while(src.tellg()!=stop){
   G hi,lo;W keep;uint16_t len;
   src.read((char*)&hi,24).read((char*)&lo,24).read((char*)&keep,8).read((char*)&len,2);
   assert(src&&len>0);sub.resize(len);src.read((char*)sub.data(),2*len);assert(src);
   V q=spectrum(ls[sub[0]]);int count=0;
   for(int i=0;i<5;i++){q[i]+=popcount(hi[i]);count+=q[i]%2==0;}
   q[5]=37;
   G all=ls[sub[0]];
   for(auto ix:sub){
      G l=ls[ix];assert(lo[5]==l[5]&&spectrum(l)==spectrum(ls[sub[0]]));
      all=joint(all,l);if(keep)assert(!(keep&~always(joint(l,hi))));
   }
   assert(lo==all);pairs+=len;n++;
   if(count<3)continue;
   assert(keep);Visit v(lo,hi);for(W z=keep;z;z&=z-1){
       int k=countr_zero(z),x=k&31;int side=1^(k>>5)^(popcount(U(x))&1);
       v.mat[side][5]|=1u<<x;
   }
   V p={0,1,2,3,4,5};stable_sort(p.begin(),p.end()-1,[&](int i,int j){return q[i]<q[j];});
   int dest[64]={};W holes=0;G g[2]={};V target;
   for(int k=0;k<64;k++){
      int j=0;for(int a=0;a<6;a++)j|=(k>>p[a]&1)<<a;
      dest[k]=j;if(v.holes>>k&1)holes|=1ull<<j;
   }
   for(int a=0;a<6;a++){
     int i=p[a];target[a]=q[i];
     for(int j=0;j<2;j++)for(U t=v.mat[j][i];t;t&=t-1){
        int x=dest[odd(i,countr_zero(t))];int k=(x%(1<<a))|((x>>(a+1))<<a);
        g[j][a]|=1u<<k;
     }
   }
   hist[target]+=len;
   cout<<holes;for(auto b:g)for(U u:b)cout<<" "<<u;for(int k:target)cout<<" "<<k;cout<<"\n";
 }
 cerr<<n<<" "<<pairs<<endl;
 for(auto [q,c]:hist){for(int k:q)cerr<<k<<" ";cerr<<c<<endl;}
}
