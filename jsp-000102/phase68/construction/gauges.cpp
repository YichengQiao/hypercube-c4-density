// Eliminate all outside spins exactly, then search the signed sparse vector.
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
using namespace std;
using U=uint64_t;
using Word=array<unsigned char,128>;
static U state=680193;
static unsigned rand32(){state^=state<<13;state^=state>>7;state^=state<<17;return state>>32;}
static int signof[64][6],nb[64][6];
static U bit(int x){return U(1)<<x;}
int main(int argc,char** argv){
 if(argc!=4)return 2;
 const int restarts=atoi(argv[1]),steps=atoi(argv[2]);ofstream output(argv[3]);
 for(int x=0;x<64;x++)for(int d=0;d<6;d++){nb[x][d]=x^(1<<d);signof[x][d]=popcount(unsigned(x&((1<<d)-1)))%2?-1:1;}
 for(int h:{11,12,28,29}){
   int maximum=-1000,found=0,threshold=h<20?54:66,elite=0;set<Word> saved;
   array<int,128> bestHist{};
   for(int r=0;r<restarts;r++){
     array<int,64> vertices{},spin{},sum{};
     for(int x=0;x<64;x++)vertices[x]=x;
     for(int x=0;x<h;x++){int k=x+rand32()%(64-x);swap(vertices[x],vertices[k]);spin[vertices[x]]=(rand32()&1)?1:-1;}
     int score=0;
     for(int x=0;x<64;x++){
       for(int d=0;d<6;d++)sum[x]+=signof[x][d]*spin[nb[x][d]];
       if(!spin[x])score+=abs(sum[x]);
     }
     int localBest=-1000,taken=0;
     for(int it=0;it<steps;it++){
       if(score>=threshold&&score>localBest&&taken<3){
         int full[64];U holes=0,positive=0,enforced=0,ties=0;
         for(int x=0;x<64;x++){
           if(spin[x]){holes|=bit(x);if(spin[x]>0)positive|=bit(x);full[x]=spin[x];}
           else{if(!sum[x])ties|=bit(x);full[x]=sum[x]>0?1:sum[x]<0?-1:(rand32()&1?1:-1);}
           if(full[x]>0)enforced|=bit(x);
         }
         Word w{};
         for(int x=0;x<64;x++){
           for(int d=0;d<6;d++){
             int y=nb[x][d];bool lower=signof[x][d]*full[x]*full[y]>0;
             bool top=lower^(bool(spin[x])==bool(spin[y]));
             w[x]|=lower<<d;w[x|64]|=top<<d;
           }
           if(!spin[x]){w[x]|=64;w[x|64]|=64;}
         }
         if(saved.insert(w).second){
           output<<h<<" "<<score<<" "<<holes<<" "<<positive<<" "<<enforced<<" "<<ties<<"\n";found++;
         }
         taken++;
       }
       maximum=max(maximum,score);localBest=max(localBest,score);
       int at=rand32()%h,bt=h+rand32()%(64-h);
       int x=vertices[at],y=vertices[bt];
       int old=spin[x],next=rand32()&1?1:-1;
       bool only=(rand32()%5)==0;
       int delta=0;
       if(only){y=x;next=-old;}
       else{delta+=abs(sum[x]) - abs(sum[y]);}
       // At each perturbed neighbor account for its old and new contribution,
       // including the two sites whose active / outside status changes.
       int sites[12],change[64]={},sz=0;
       for(int d=0;d<6;d++){
         int v=nb[x][d];sites[sz++]=v;change[v]-=old*signof[x][d];
       }
       for(int d=0;d<6;d++){
         int v=nb[y][d];if(change[v]==0)sites[sz++]=v;change[v]+=next*signof[y][d];
       }
       for(int j=0;j<sz;j++){
         int v=sites[j];bool outside=only?!spin[v]:((!spin[v]&&v!=y)||v==x);
         if(outside)delta+=abs(sum[v]+change[v])-abs(sum[v]);
       }
       const double T=1.6*(1.-double(it)/steps)+0.10;
       if(delta<0 && double(rand32())/4294967296.0>=exp(delta/T))continue;
       for(int j=0;j<sz;j++){int v=sites[j];sum[v]+=change[v];}
       score+=delta;
       if(!only){swap(vertices[at],vertices[bt]);spin[x]=0;}
       spin[y]=next;
     }
     if(localBest>=threshold)elite++;
     bestHist[localBest]++;
   }
   cout<<h<<" max "<<maximum<<" satisfying restarts "<<elite<<" stored "<<found<<" hist";
   for(int j=0;j<128;j++)if(bestHist[j])cout<<" "<<j<<":"<<bestHist[j];cout<<"\n";
 }
}
