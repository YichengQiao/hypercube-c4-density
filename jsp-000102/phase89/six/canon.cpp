#include "frame.hpp"
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    set<array<int,15>> seen;int d;long long n=0;
    while(cin>>d){
      n++;array<int,15> a,b;for(int&e:a)cin>>e;
      int t=0,p[8];array<pair<int,int>,8> order;
      for(int i=0;i<8;i++){
         int h[3]{};for(int j=0;j<15;j++)h[a[j]%8==i?2:((a[j]/8)>>i)&1]+=j<6?10:1;
         if(h[0]<h[1])t|=1<<i;
         order[i]={100*h[2]+min(h[0],h[1]),i};
      }
      sort(order.begin(),order.end());
      for(int i=0;i<8;i++)p[order[i].second]=i;
      for(int j=0;j<15;j++){
         int x=(a[j]/8)^t,y=0;
         for(int i=0;i<8;i++)y|=((x>>i)&1)<<p[i];
         b[j]=edge(y,p[a[j]%8]);
      }
      sort(b.begin(),b.begin()+6);sort(b.begin()+6,b.end());
      if(seen.insert(b).second){cout<<d;for(int e:a)cout<<" "<<e;cout<<'\n';}
    }
    cerr<<n<<" "<<seen.size()<<endl;
}
