// First store all final physical signatures. Every independent word must
// then have a listed signature or shorten on the cut of <=4 actual vertices.
#include "key.hpp"
#include <fstream>
bool shrink(V w){
 int d[256]={};bool mark[2048]={};
 for(int e:w){++d[e/8];++d[e/8+(1<<(e%8))];mark[e]=true;}
 V p,s;
 for(int i=0;i<256;i++)if(d[i]>=2)p.push_back(i);
 auto rec=[&](auto&&go,int st,int weight)->bool{
    if(weight<0)return true;
    if(s.size()>=4)return false;
    for(int j=st;j<int(p.size());j++){
      int x=p[j],q=8-2*d[x];
      for(int y:s)if(has_single_bit(unsigned(x^y))){
        q+=mark[min(x,y)*8+countr_zero(unsigned(x^y))]?2:-2;
      }
      s.push_back(x);
      if(go(go,j+1,weight+q))return true;
      s.pop_back();
    }
    return false;
 };
 return rec(rec,0,0);
}
int main(int argc,char**argv){
 set<Key>K;long all=0,hit=0,cut=0;
 ifstream f(argv[1]);V w(15);
 while(f>>w[0]){
    for(int i=1;i<15;i++)f>>w[i];
    assert(set<int>(w.begin(),w.end()).size()==15);
    for(int e:w)assert(e>=0&&e<2048&&!(e>>(3+e%8)&1));
    K.insert(card(w,5));all++;
 }
 while(cin>>w[0]){
    for(int i=1;i<15;i++)cin>>w[i];
    if(K.contains(card(w,5))){hit++;continue;}
    assert(shrink(w));cut++;
 }
 cout<<all<<" "<<K.size()<<" "<<hit<<" "<<cut<<endl;
}
