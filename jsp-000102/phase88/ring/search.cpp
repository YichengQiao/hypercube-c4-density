#include<bits/stdc++.h>
using namespace std;
int addr(int x,int d){return 8*(x&~(1<<d))+d;}
int endv(int e){return e/8+(1<<(e%8));}
int flag(int e){return 1<<(e%8);}
vector<int> ed;
vector<array<int,3>> nb[2048];
array<int,3> path(int e,int d){return {addr(e/8,d),addr(endv(e),d),addr((e/8)^(1<<d),e%8)};}
bool orig[2048],plus0[2048],minus0[2048];
int mn[256],A[4],choice[4],M[7];
vector<array<int,3>> req;
set<int> typ;
long hist[64],pats;
void run(){
 int ct[2048]={};
 for(int d:M)for(auto row:nb[d])for(int a:row)if(!orig[a]&&!plus0[a]){
     bool ok=true;
     for(int b:row)if(a!=b&&plus0[b])ok=false;
     if(ok)ct[a]++;
 }
 vector<int> more;
 for(int a:ed){
    if(ct[a]<mn[a/8]+mn[endv(a)]-7)continue;
    int k=0;
    for(auto row:nb[a]){
       bool has=false,no=false;
       for(int b:row){has|=minus0[b];no|=plus0[b];}
       if(has&&!no)k++;
    }
    if(k>=mn[a/8]+mn[endv(a)]-7)more.push_back(a);
 }
 for(int a:more)typ.insert(a);
 hist[more.size()]++;
 assert(more.size()<4);

}
void pick(int i){
 if(i==6){run();return;}
 for(int e:req[i]){
   assert(orig[e]&&!minus0[e]);
   M[i+1]=e;minus0[e]=true;pick(i+1);minus0[e]=false;
 }
}
void radial(int i,int J){
 if(i==4){
   req.clear();fill_n(orig,2048,false);
   for(int z=0;z<4;z++){
     for(int e:path(A[z],z+1))orig[e]=true;
     for(int t=0;t<3;t++)if((choice[z]>>t)&1){
        req.push_back(path(A[z],5+t));
        for(int e:req.back())orig[e]=true;
     }
   }
   assert(req.size()==6&&orig[0]);
   pats++;pick(0);return;
 }
 for(unsigned q=0;q<8;q++)if(popcount(q)==2-(i==0)-(i==J)){
    choice[i]=q;radial(i+1,J);
 }
}
int main(){
  for(int x=0;x<256;x++)for(int d=0;d<8;d++)if(!(x>>d&1)){
    int e=addr(x,d);ed.push_back(e);
    for(int t=0;t<8;t++)if(t!=d)nb[e].push_back(path(e,t));
  }
  M[0]=0;minus0[0]=true;
  for(int i=0;i<4;i++){A[i]=addr(1<<(1+i),0);plus0[A[i]]=true;}
  for(int J:{0,1}){
    fill_n(mn,256,5);
    mn[2]=mn[1+(2<<J)]=4;
    radial(0,J);
  }
  assert(typ.size()==9&&pats==108&&hist[0]==11988&&hist[1]==43254&&hist[2]==22599&&hist[3]==891);
  cerr<<pats<<endl;
  for(int i=0;i<64;i++)if(hist[i])cerr<<i<<" "<<hist[i]<<endl;
}
