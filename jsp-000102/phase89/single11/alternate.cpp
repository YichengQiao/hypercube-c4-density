// Independent exterior completion on fixed B, x and interior slots.
// The input seed is an arbitrary 15-edit completion. Enumerate all replacements
// of its exterior, using explicit 1792-face signs and pointwise copying.
#include <bits/stdc++.h>
using namespace std;
using L=vector<int>;
int hi(int e){return e/8+(1<<(e%8));}
L ff[2048],diag,chosen;
int cnt[1792],deg[256],wt,r,n;
void toggle(int e,int d){
    deg[e/8]+=d;deg[hi(e)]+=d;
    for(int f:ff[e])wt+=((cnt[f]+=d)&1)?1:-1;
}
void emit(){
    if(wt!=57)return;
    int v[8]={},a[8][2]={},c[8][2]={};
    for(int j=0;j<1792;j++)if(cnt[j]%2)
      for(int i=0;i<8;i++)if(diag[j]>>i&1)v[i]++;
    for(int e:chosen){
       bool hit=false;
       for(int f:ff[e]){
          int d=countr_zero(unsigned(diag[f]^(1<<(e%8))));
          int s=e>>(d+3)&1;
          a[d][s]++;
          if(cnt[f]%2==0){hit=true;c[d][s]++;}
       }
       if(!hit)return;
    }
    assert(v[7]==11);
    for(int j=0;j<8;j++){
       if(v[j]<11||v[j]+2*min(c[j][0],c[j][1])<(v[j]==11?17:15))return;
       if(v[j]==11&&(a[j][0]+a[j][1]==15||
          (a[j][0]+a[j][1]==14&&min(a[j][0],a[j][1])<n)))return;
    }
    for(int i=0;i<128;i++)if(deg[i]+deg[128+i]>7)return;
    for(int e:chosen)cout<<e<<" ";
    cout<<endl;
}
void branch(L p){
    int k=15-chosen.size();
    if(!k){emit();return;}
    int due=(wt+7*k-57)/2;
    if(due<0)return;
    vector<pair<int,int>> opts;
    for(int e:p){
       if(deg[e/8]>=(e/8==r?3:4)||deg[hi(e)]>=(hi(e)==r?3:4))continue;
       int q=0;
       for(int f:ff[e])q+=cnt[f]&1;
       if(q<=due)opts.emplace_back(q,e);
    }
    // A slot with q>due is impossible by placing it first.
    // Total cancellation is monotone under insertions in any order.
    sort(opts.begin(),opts.end());
    p.clear();
    for(auto [q,e]:opts){
       if(q*k+k*(k-1)/2>=due){
          chosen.push_back(e);toggle(e,1);
          if(k==1)emit();else branch(p);
          toggle(e,-1);chosen.pop_back();
       }
       p.push_back(e);
    }
}
int main(){
    for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)for(int x=0;x<256;x++)if(!(x&((1<<i)|(1<<j)))){
       for(int e:{8*x+i,8*x+j,8*(x+(1<<i))+j,8*(x+(1<<j))+i})
          ff[e].push_back(diag.size());
       diag.push_back((1<<i)+(1<<j));
    }
    assert(diag.size()==1792);
    int t[15],m=0;for(int& e:t)cin>>e;
    while(t[m]>=1024)++m;
    n=14-m;r=t[m]/8;
    L p;
    for(int e=0;e<1024;e++)if(!ff[e].empty()&&hi(e)<128){
       bool arm=r==e/8||r==hi(e),same=find(t,t+m,e+1024)!=t+m;
       if(arm==same)p.push_back(e);
    }
    for(int e:t)if(find(p.begin(),p.end(),e)==p.end()){
       chosen.push_back(e);toggle(e,1);
    }
    branch(p);
}
