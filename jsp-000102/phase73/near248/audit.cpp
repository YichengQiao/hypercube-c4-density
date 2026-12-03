#include<bits/stdc++.h>
#include<immintrin.h>
using namespace std;
using W=uint64_t;using I=int64_t;
using Q=array<int,6>;
int main(){
 cin.tie(nullptr);ios::sync_with_stdio(false);
 vector<int> price[6];
 for(int d=1;d<=4;d++)for(int j=0;j<1<<(1<<d);j++){
   int x;cin>>x;assert(x>=0 && x<=d*(1<<d));price[d].push_back(x);
 }
 price[5]={80,85,90,95,100,101,104,107,108,109,110,111,112,112};
 vector<W> ends;
 for(int d=0;d<6;d++)for(int k=0;k<32;k++){
   int x=_pdep_u32(k,63^(1<<d));
   ends.push_back((1ull<<x)|(1ull<<(x+(1<<d))));
 }
 struct Face {int rank;W points;vector<int> es;};
 vector<Face> faces;
 for(unsigned axes=1;axes<63;axes++)if(popcount(axes)>1)
  for(int z=0;z<64;z++)if((z&axes)==0){
    Face f{popcount(axes)};for(int y=0;y<64;y++)if((y&(63^axes))==z)f.points|=1ull<<y;
    for(int i=0;i<192;i++)if(!(ends[i]&~f.points))f.es.push_back(i);
    faces.push_back(f);
  }
 assert(faces.size()==472);
 W h;int k,l,all=0,prior=0,accepted=0,masks=0;
 while(cin>>h>>k>>l){
   all++;prior+=k;assert(popcount(h)==13);
   vector<Q> v(k);vector<int> ok(k),acc(k,1);
   for(int i=0;i<k;i++){for(int& e:v[i])cin>>e;cin>>ok[i];}
   for(int r=0;r<l;r++){
     int n;cin>>n;I B=0;array<I,192>w;w.fill(100000);
     for(int i=0;i<n;i++){
       int j,c;cin>>j>>c;assert(j>=0&&j<472&&c>=0&&c<10000000);
       auto &f=faces[j];
       int ix=f.rank==5?popcount(h&f.points):int(_pext_u64(h,f.points));
       B+=I(price[f.rank][ix])*c;
       for(int y:f.es) w[y]-=c;
     }
     // Choose a common threshold for each column/target and sum hinge penalties.
     array<array<I,46>,6> opt;
     for(int j=0;j<6;j++){
       vector<I> t;
       for(int y=j*32;y<(j+1)*32;y++){
         t.push_back(w[y]);if(h&ends[y])t.push_back(w[y]);
       }
       sort(t.begin(),t.end());
       for(int b=37;b<=45;b++){
         auto &s=opt[j][b];if(b>(int)t.size()){s=-10000000000000ll;continue;}
         I threshold=t[t.size()-b];s=threshold*b;
         for(I z:t)s+=max(I(0),z-threshold);
       }
     }
     for(int i=0;i<k;i++){
       I b=B;
       for(int j=0;j<6;j++){assert(v[i][j]>=37&&v[i][j]<=45);b+=opt[j][v[i][j]];}
       if(b<24800000)acc[i]=0;
     }
   }
   assert(acc==ok);
   int s=accumulate(acc.begin(),acc.end(),0);accepted+=s;masks+=(s>0);
 }
 cout<<all<<" "<<prior<<" "<<masks<<" "<<accepted<<"\n";
}
