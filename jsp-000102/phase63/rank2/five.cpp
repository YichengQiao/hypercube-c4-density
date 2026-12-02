#define main four_dimensional_entry
#include "front.cpp"
#undef main
#ifdef __BMI2__
#include <immintrin.h>
#endif
#include <unordered_map>
#include <unordered_set>
// Compress physical mask bits in ascending vertex order, with repeats allowed in a quotient projection.
struct Lift{
 array<array<Word,256>,4> b{};
 explicit Lift(const vector<int>& v){
  for(int j=0;j<4;j++)for(int x=1;x<256;x++){
   int u=countr_zero(unsigned(x))+8*j;Word m=0;
   for(int t=0;t<32;t++)if(v[t]==u)m|=Word(1)<<t;
   b[j][x]=b[j][x&(x-1)]|m;
  }
 }
 Word get(Word w)const{return b[0][w&255]|b[1][w>>8&255]|b[2][w>>16&255]|b[3][w>>24];}
};
array<vector<int>,5> capv;
array<vector<Word>,32> part;
unordered_map<Word,int> limits;
unordered_set<Word> veto;
static inline Word pack(Word w,Word mask){
#ifdef __BMI2__
 return _pext_u32(w,mask);
#else
 Word out=0,bit=1;
 for(Word s=mask;s;s&=s-1,bit<<=1)if(w&(s&-s))out|=bit;
 return out;
#endif
}
#ifdef PHYSICAL_DIRECTION_INTEGERS
// With the total fixed, complements turn all constraints into singleton or pair intervals.
bool integer_total(const int U[32],int total){
 array<int,5> d{1,2,4,8,16};array<int,5> x{};
 sort(d.begin(),d.end(),[&](int a,int b){return U[a]+U[31^a]<U[b]+U[31^b];});
 auto go=[&](auto&& self,int k,int sum)->bool{
   int lo=max(0,total-U[31^d[k]]),hi=U[d[k]];
   for(int j=0;j<k;j++){
     int pair=d[j]|d[k];lo=max(lo,total-U[31^pair]-x[j]);hi=min(hi,U[pair]-x[j]);
   }
   if(k==4)return lo<=total-sum&&total-sum<=hi;
   if(k==3){
     int lo2=max(0,total-U[31^d[4]]),hi2=U[d[4]];
     for(int j=0;j<3;j++){
       int pair=d[j]|d[4];lo2=max(lo2,total-U[31^pair]-x[j]);hi2=min(hi2,U[pair]-x[j]);
     }
     int rem=total-sum,duo=d[3]|d[4];
     return lo<=hi&&lo2<=hi2&&max(lo,rem-hi2)<=min(hi,rem-lo2)&&rem<=U[duo]&&rem>=total-U[31^duo];
   }
   for(x[k]=lo;x[k]<=hi;x[k]++)if(self(self,k+1,sum+x[k]))return true;
   return false;
 };
 return go(go,0,0);
}
#endif
Word norm(Word w){
 // Zero, full included. At the minimum, the highest bit is absent unless full.
 Word best=w;
 for(int i=1;i<32;i++)best=min(best,tr[i](w));
 return best;
}
int coprice(Word m){
 auto it=limits.find(m);if(it!=limits.end())return it->second;
 int val[32]={};
 for(unsigned a=1;a<=31;a++){
   int d=popcount(a);
   if(d<5){for(Word cell:part[a])val[a]+=capv[d][pack(m,cell)];}
   else val[a]=min(112,100+int(popcount(m)));
   if(d>1){
    int sum=0;for(unsigned z=a;z;z&=z-1)sum+=val[a^(z&-z)];
    val[a]=min(val[a],sum/(d-1));
    for(unsigned b=(a-1)&a;b>(a^b);b=(b-1)&a)val[a]=min(val[a],val[b]+val[a^b]);
   }
 }
#ifdef PHYSICAL_DIRECTION_INTEGERS
 while(!integer_total(val,val[31]))--val[31];
#endif
 limits[m]=val[31];return val[31];
}
int main(){
 for(int t=0;t<32;t++){array<int,32> a;for(int i=0;i<32;i++)a[i]=i^t;tr[t].setup(a);}
 for(unsigned s=1;s<32;s++)for(unsigned a=0;a<32;a++)if(!(a&s)){
    Word cell=0;for(unsigned v=0;v<32;v++)if((v&~s)==a)cell|=Word(1)<<v;
    part[s].push_back(cell);
 }
 for(int d=1;d<=4;d++){capv[d].resize(1<<(1<<d));for(int& v:capv[d])cin>>v;}
 int nv;cin>>nv;for(int i=0;i<nv;i++){Word w;cin>>w;veto.insert(norm(w));}
 for(int typ;cin>>typ;){
   array<int,7> dirs;for(auto& d:dirs)cin>>d;
   array<int,128> q{};for(int x=1;x<128;x++)q[x]=q[x&(x-1)]^dirs[countr_zero(unsigned(x))];
   vector<vector<Lift>> cells;
   for(int a=1;a<128;a++)if(popcount(unsigned(a))==5){
     vector<Lift> row;
     for(int b=0;b<128;b++)if(!(a&b)){
       vector<int> vs;for(int x=0;x<128;x++)if((x&~a)==b)vs.push_back(q[x]);
       row.emplace_back(vs);
     }
     cells.push_back(std::move(row));
   }
   int n;cin>>n;
   for(int j=0;j<n;j++){
      Word w;int mult;cin>>w>>mult;
      bool base=true,priced=true;int worst_base=10000,worst_price=10000;
      for(auto& line:cells){
        int h=0,k=0;
        for(auto& l:line){auto m=norm(l.get(w));int p=coprice(m);h+=p;k+=veto.contains(m)?min(p,106):p;}
        worst_base=min(worst_base,h);worst_price=min(worst_price,k);
        if(k<425)priced=false;
        if(h<425){base=false;break;}
      }
      cout<<typ<<' '<<w<<' '<<mult<<' '<<base<<' '<<priced<<' '<<worst_base<<' '<<worst_price<<'\n';
   }
 }
 cerr<<"distinct normalized five-dimensional masks priced "<<limits.size()<<'\n';
}
