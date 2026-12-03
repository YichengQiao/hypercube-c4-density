#define main old_main
#include "../../phase72/bulk/alternative.cpp"
#undef main
using P=array<int,6>;
P key(S a,S b){
 P u,v;
 for(int d=0;d<6;d++)u[d]=a[d]*32+b[d],v[d]=b[d]*32+a[d];
 sort(u.begin(),u.end()); sort(v.begin(),v.end());return min(u,v);
}
struct Case{long count=0,full=0;bool pass=false;G x,y;map<int,int> hist;};
int main(int argc,char**argv){
   Data d(argv[1]);map<P,Case> cases;
   P v;while(cin>>v[0]){for(int i=1;i<6;i++)cin>>v[i];cases[v];}
   ifstream bank(argv[1]);
   for(int id=0;id<122;id++){
      G r;int mass;for(auto &x:r)bank>>x;bank>>mass;
      G g=unpack(r);S a=counts(g);assert(is_sorted(a.begin(),a.end()));
      for(auto [b,index]:d.groups){
          S z=b;sort(z.begin(),z.end());if(a>z)continue;
          auto it=cases.find(key(a,b));if(it==cases.end())continue;
          auto &c=it->second;auto[l,h]=index;c.full+=h-l;
          for(int i=l;i<h&&!c.pass&&c.count<atoi(argv[2]);i++){
             G f=d.b[i];auto k=compute(g,f).count;c.count++;c.hist[k]++;
             if(k<=27){c.pass=true;c.x=g;c.y=f;}
          }
      }
   }
   for(auto [p,c]:cases){
      for(auto d:p)cout<<d<<" ";cout<<c.full<<" "<<c.count<<" "<<c.pass<<" ";
      if(c.pass){for(G u:{c.x,c.y})for(auto x:u)cout<<x<<" ";}
      else for(auto [j,n]:c.hist)cout<<j<<" "<<n<<" ";
      cout<<"\n";
   }
}
