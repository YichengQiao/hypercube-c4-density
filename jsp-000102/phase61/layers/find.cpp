// Generate dense, fully odd Q7 parents by vertex switches, then solve an exact
// small directional marginal problem by removing edges of each parent.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
U seed=0x6107ac9bd1e45627ULL;
U ran(){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed;}
array<int,128> spin{},deg{};
int amount=0;
int selected(int x,int d){return (popcount(unsigned(x&((1<<d)-1)))^spin[x]^spin[x^(1<<d)])&1;}
array<int,7> spec{},left6{},todo{},demand{};
array<vector<int>,7> edges;
vector<int> del;
int heavy,quantity,depthcap;
long long search_nodes=0,parents=0,profile_trials=0;
set<array<U,2>> mothers;
set<vector<int>> outputs;
array<int,3> hits{};
bool fill(int left,int floor=0){
 if(--depthcap<0)return false;
 search_nodes++;
 if(!left)return true;
 int choose=-1,smallest=999;
 vector<int> options;
 for(int d=0;d<7;d++)if(todo[d]){
    vector<int> allowed;
    for(int x:edges[d]){
        int enc=8*x+d;
        if(find(del.begin(),del.end(),enc)!=del.end())continue;
        bool okay=true;
        for(int i=0;i<7 && okay;i++)if(i!=heavy&&i!=d){
            int z=1-((x>>i)&1),next=demand[i]-z;
            okay=next>=0&&next<=left-1-todo[i];
        }
        if(okay)allowed.push_back(x);
    }
    if(int(allowed.size())<todo[d])return false;
    if(int(allowed.size())<smallest){smallest=allowed.size();choose=d;options.swap(allowed);}
 }
 assert(choose>=0);
 unsigned shift=ran()%options.size();
 for(unsigned j=0;j<options.size();j++){
    int x=options[(j+shift)%options.size()];del.push_back(8*x+choose);--todo[choose];
    for(int i=0;i<7;i++)if(i!=choose&&i!=heavy)demand[i]-=1-((x>>i)&1);
    if(fill(left-1))return true;
    for(int i=0;i<7;i++)if(i!=choose&&i!=heavy)demand[i]+=1-((x>>i)&1);
    ++todo[choose];del.pop_back();if(depthcap<0)return false;
 }
 return false;
}
void try_parent(int limit,int attempt){
 if(amount<299)return;
 bool plausible=false;
 for(int e=298;e<=300;e++)if(hits[e-298]<limit&&amount>e&&amount-e<=7){
    const int h=1539-5*e;
    for(int j=0;j<7;j++)if(spec[j]>=h&&spec[j]-h<=amount-e){
       int gap=0,cnt=0;
       for(int i=0;i<7;i++)if(i!=j){
           if(spec[i]<e-257){gap=100;break;}
           cnt+=spec[i]<e-256;gap+=max(0,(e-256)-spec[i]);
       }
       if(cnt<=3 && gap<=3)plausible=true;
    }
 }
 if(!plausible)return;
 array<U,2> label{};
 for(int x=0;x<128;x++)if(spin[x]!=spin[0])label[x/64]|=U(1)<<(x%64);
 if(!mothers.insert(label).second)return;
 parents++;
 for(int d=0;d<7;d++){edges[d].clear();left6[d]=0;}
 for(int d=0;d<7;d++)for(int x=0;x<128;x++)if(!(x>>d&1)&&selected(x,d)){
     edges[d].push_back(x);
     for(int i=0;i<7;i++)if(i!=d&&!(x>>i&1))left6[i]++;
 }
 for(int e=298;e<=300;e++){
  if(amount<=e||amount-e>7||hits[e-298]>=limit)continue;
  for(int h=0;h<7;h++)if(spec[h]>=1539-5*e){
   for(int dense=1;dense<128;dense++)if(!(dense>>h&1)&&popcount(unsigned(dense))==3){
    array<int,7> quota{};
    for(int i=0;i<7;i++)quota[i]=spec[i]-(i==h?1539-5*e:e-256-((dense>>i)&1));
    if(*min_element(quota.begin(),quota.end())<0)continue;
    for(int orient=dense;;orient=(orient-1)&dense){
     heavy=h;todo=quota;bool ok=true;int left=amount-e;
     for(int i=0;i<7;i++)if(i!=h){
         demand[i]=left6[i]-128-((orient>>i)&1);
         if(demand[i]<0||demand[i]>left-quota[i])ok=false;
     }
     if(ok){
        del.clear();depthcap=1400;profile_trials++;
        if(fill(left)){
          vector<int> id={e,h};for(int x=0;x<128;x++)id.push_back(spin[x]^spin[0]);
          sort(del.begin(),del.end());id.insert(id.end(),del.begin(),del.end());
          if(outputs.insert(id).second){
              ++hits[e-298];cout<<"word "<<e<<' '<<h<<' '<<attempt<<' '<<amount<<' ';
              for(int x=0;x<128;x++)cout<<(spin[x]^spin[0]);for(int m:del)cout<<' '<<m;cout<<'\n';
              if(hits[e-298]==1)cout.flush();
          }
          goto next_target;
        }
     }
     if(orient==0)break;
    }
   }
  }
  next_target:;
 }
}
int main(int argc,char**argv){
 int trials=argc>1?atoi(argv[1]):5000,limit=argc>2?atoi(argv[2]):48;
 for(int attempt=0;attempt<trials;attempt++){
    int axis=attempt%7;
    const int bias=(attempt%12<3?0:(attempt%12<6?2:(attempt%12<9?4:6)));
    for(auto& s:spin)s=ran()&1;
    deg.fill(0);spec.fill(0);amount=0;
    for(int x=0;x<128;x++)for(int d=0;d<7;d++)if(!(x>>d&1)&&selected(x,d)){
        deg[x]++;deg[x^(1<<d)]++;spec[d]++;amount++;
    }
    for(int step=0;step<14500;step++){
       int x=ran()&127,q=step/1450,ds=7-2*deg[x];
       int change=8*ds+bias*(1-2*selected(x,axis));
       if(change<0){
          unsigned t=ran()&65535;
          int cost=-change;
          int cutoff=(cost<=4?32000:cost<=8?20000:cost<=14?12500:cost<=20?5200:cost<=26?2700:cost<=32?800:cost<=38?400:cost<=46?80:2);
          cutoff/=q+1;if(cost>16)cutoff/=q+1;
          if(q==9||t>=unsigned(cutoff))continue;
       }
       for(int d=0;d<7;d++){
           int gain=1-2*selected(x,d);spec[d]+=gain;deg[x^(1<<d)]+=gain;
       }
       deg[x]=7-deg[x];amount+=ds;spin[x]^=1;
       if(amount>=299&&ds>0)try_parent(limit,attempt);
    }
    if(*min_element(hits.begin(),hits.end())>=limit){cout<<"done "<<attempt+1<<' ';break;}
    if(attempt+1==trials)cout<<"done "<<trials<<' ';
 }
 cout<<parents<<' '<<profile_trials<<' '<<search_nodes;for(int h:hits)cout<<' '<<h;cout<<'\n';
}
