#include "../../phase80/broad/geometry.hpp"
int pc(int x){return popcount(unsigned(x));}
int main(int argc,char**argv){
 int v=atoi(argv[1]),m=atoi(argv[2]),h=atoi(argv[3]);
 geometry();Shape b(m);
 int z=atoi(argv[4]),n=15-z-m;assert(z==0||z==1);
 Shapes seen,words;long tested=0, good=0;
 while(cin>>b[0]){
  for(int j=1;j<m;j++)cin>>b[j];
  int links[128]={};
  for(int i=0;i<m;i++)for(int v:{b[i]/8,endv(b[i])})links[v]|=1<<i;
  for(int i=0;i<(z?128:1);i++)if(!z||pc(links[i])<=2){
     int k=n-(15-v)/2-z*(3-pc(links[i]));
     if(k<0)continue;
     assert(k<=3);
     set<int> R(b.begin(),b.end());
     if(z)for(int a:{i})for(int h=0;h<7;h++)if(!R.erase(edge(a,h)))R.insert(edge(a,h));
     Shape H(R.begin(),R.end());
     if(z&&!seen.insert(canonical(H)).second)continue;
     int need=3*n-h/2;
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
     if(z)for(int a:{i}){w.push_back(edge(a,7));flip(edge(a,7)); deg[a]=2;}
     auto rec=[&](auto&&self, int size,int pos,int c)->void{
       if(size==n){
         assert(L[7]==v&&accumulate(L,L+8,0)==106);
         tested++;
         if(*min_element(L,L+8)<v)return;
         for(int a:w){bool hit=false;for(int f:squares[a])hit|=!parity[f];if(!hit)return;}
     int sums[256]={};
     for(int e:w){sums[e/8]|=1<<(e%8);sums[endv(e)]|=1<<(e%8);}
     for(int t=0;t<256;t++)if(popcount(unsigned(sums[t]))==4){
        for(int i=0;i<8;i++)if(!(sums[t]>>i&1)){
           if(popcount(unsigned(sums[t^(1<<i)]))==4)return;
           bool hit=false;for(int f:squares[edge(t,i)])hit|=!parity[f];if(!hit)return;
        }
     }
     for(int k=0;k<7;k++)if(L[k]<=9){
        int w0=0,w1=0;
        for(int e:w)if(e%8!=k) {
           if((e/8)>>k&1)w1++;else w0++;
        }
        if(2*min(w0,w1)+L[k]<15)return;
     }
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
         bool seenEdge[1024]={};int out[255],len=0;
         auto add=[&](int e){
           if(endv(e)>=128||seenEdge[e])return;
           seenEdge[e]=true;out[len++]=e;
         };
         for(int e:H)seenEdge[e]=true;
         for(int u=n-k;u<size;u++)seenEdge[w[m+z+u]]=true;
         for(int u=0;u<size;u++)for(int e:neighbors[w[m+z+u]])add(e);
         if(z&&k>=2){
           for(int j=0;j<7;j++)add(edge(i,j));
           for(int a:b)add(a);
         }
         for(int j=0;j<len;j++)use(out[j],0);
       }
     };
     rec(rec,0,0,0);
  }
 }

 cerr<<"result "<<seen.size()<<" "<<tested<<" "<<good<<" "<<words.size()<<endl;
 for(auto&w:words){for(int e:w)cout<<e<<" ";cout<<"\n";}
}
