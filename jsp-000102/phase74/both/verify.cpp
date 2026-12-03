#include<bits/stdc++.h>
using namespace std;
using U=uint32_t;using W=uint64_t;
struct Row{
 W h;U site[2][6];int count[6];
};
bool next(istream&f,Row&v){
 if(!(f>>v.h))return false;
 for(auto&s:v.site)for(auto&t:s)f>>t;
 for(int&k:v.count)f>>k;
 assert(f);return true;
}
int compress(int x,int d){return (x & ((1<<d)-1)) | ((x & (63-((2<<d)-1)))>>1);}
struct Map{
 int side,axis[6],pre[64];U edge[6][32];
};
int main(int argc,char**argv){
 assert(argc==7); // group stream, map, and four input streams
 vector<Map> maps;array<int,6>a{0,1,2,3,4,5};
 do{for(int t=0;t<64;t++){
    Map j{};j.side=t>>5;
    for(int i=0;i<6;i++)j.axis[a[i]]=i;
    for(int x=0;x<64;x++){
       int y=t&31;
       for(int i=0;i<6;i++)if(x>>i&1)y^=1<<a[i];
       j.pre[y]=x;
       for(int i=0;i<6;i++)j.edge[a[i]][compress(y,a[i])]=1u<<compress(x,i);
    }
    maps.push_back(j);
 }}while(next_permutation(a.begin(),a.begin()+5));
 ifstream csv(argv[1]),index(argv[2],ios::binary);Row y;vector<Row>v;
 while(next(csv,y))v.push_back(y);
 vector<int>count(v.size());int n=0,bige=0;
 for(int f=3;f<argc;f++){
   ifstream inp(argv[f]);
   while(next(inp,y)){
     U r;uint16_t move;
     index.read((char*)&r,4);index.read((char*)&move,2);assert(index);
     count.at(r)++;n++;
     Row x=v[r];auto&m=maps.at(move);W h=0;
     for(W z=x.h;z;z&=z-1)h|=1ull<<m.pre[countr_zero(z)];
     assert(h==y.h);
     int slack=37-popcount(y.site[0][5])-popcount(y.site[1][5]);bige+=slack>24;
     for(int side=0;side<2;side++){
       int loss=0;
       for(int i=0;i<6;i++){
         assert(x.count[i]==y.count[m.axis[i]]);
         U mask=x.site[side][i],actual=y.site[side^m.side][m.axis[i]];
         loss+=popcount(actual)-popcount(mask);
         for(U k=mask;k;k&=k-1)assert(m.edge[i][countr_zero(k)]&actual);
       }
       assert(loss<=max(0,12-slack));
     }
   }
   assert(inp.eof());
 }
 assert(index.peek()==EOF);for(int z:count)assert(z);
 cout<<n<<" "<<count.size()<<" "<<bige<<endl;
}
