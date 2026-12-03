#include "../../phase80/broad/geometry.hpp"
int pc(int x){return popcount(unsigned(x));}
int main(int argc,char**argv){
 int v=atoi(argv[1]),m=atoi(argv[2]),h=atoi(argv[3]);
 geometry();Shape b(m);
 long cnt[2][3]={};
 Shapes seen,words;long tested=0, good=0;
 while(cin>>b[0]){
  for(int j=1;j<m;j++)cin>>b[j];
  int links[128]={};
  for(int i=0;i<m;i++)for(int v:{b[i]/8,endv(b[i])})links[v]|=1<<i;
  for(int i=0;i<128;i++)if(pc(links[i])<=2)for(int j=0;j<i;j++)if(pc(links[j])<=2){
     int t=pc(i^j)==1,k=(v-1)/2+t-(m-pc(links[i]^links[j]));
     if(k<0)continue;
     ++cnt[t][k];assert(k<=2);
     set<int> R(b.begin(),b.end());
     for(int a:{i,j})for(int h=0;h<7;h++)if(!R.erase(edge(a,h)))R.insert(edge(a,h));
     Shape H(R.begin(),R.end());
     if(!seen.insert(canonical(H)).second)continue;
     int n=13-m,need=3*n-h/2;
     assert(H.size()==v+n-2*k);
     int parity[16384]={},deg[256]={},L[8]={};
     Shape w;
     auto flip=[&](int e){
       int q=0;
       for(int f:squares[e]){
          int d=(parity[f]^=1)?1:-1;
          q+=d==-1&&f/256%8!=7;
          L[f/256%8]+=d;L[f/2048]+=d;
       }
       return q;
     };
     for(int a:b){w.push_back(a+1024);flip(a+1024);}
     for(int a:{i,j}){w.push_back(edge(a,7));flip(edge(a,7)); deg[a]=2;}
     auto rec=[&](auto&&self, int size,int pos,int c)->void{
       if(size==n){
         assert(L[7]==v&&accumulate(L,L+8,0)==106);
         tested++;
         if(*min_element(L,L+8)<v)return;
         for(int a:w){bool hit=false;for(int f:squares[a])hit|=!parity[f];if(!hit)return;}
         ++good;words.insert(canonical(w));return;
       }
       auto use=[&](int e,int next){
         int p=e/8,r=endv(e);
         if(deg[p]>=4||deg[r]>=4)return;
         int a=0;for(int f:squares[e])if(f/256%8!=7)a+=parity[f];
         if(c+a>need||2*(need-c-a)>n*(n-1)-size*(size+1))return;
         ++deg[p];++deg[r];flip(e);w.push_back(e);
         self(self,size+1,next,c+a);
         --deg[p];--deg[r];flip(e);w.pop_back();
       };
       if(size<n-k){
         for(int u=pos;u<=int(H.size())-(n-k-size);u++)use(H[u],u+1);
       }else{
         // Positive loss for each extra must come from a same-shore square.
         // Choose a first exterior edit adjacent to any placed edit.
         assert(k<=2);
         set<int> pass;
         for(int u=0;u<size;u++)for(int e:neighbors[w[m+2+u]])if(endv(e)<128&&!R.count(e)&&
               (size==n-k||e!=w.back()))pass.insert(e);
         if(size==n-k&&k>=2){
           for(int h=0;h<7;h++)for(int a:{i,j})if(!R.count(edge(a,h)))pass.insert(edge(a,h));
           for(int a:b)if(!R.count(a))pass.insert(a);
         }
         for(int e:pass)use(e,0);
       }
     };
     rec(rec,0,0,0);
  }
 }
 for(auto&r:cnt){for(auto n:r)cerr<<n<<" ";}cerr<<endl;
 cerr<<"result "<<seen.size()<<" "<<tested<<" "<<good<<" "<<words.size()<<endl;
 for(auto&w:words){for(int e:w)cout<<e<<" ";cout<<"\n";}
}
