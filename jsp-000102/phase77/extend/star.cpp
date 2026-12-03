#include<bits/stdc++.h>
using namespace std;
mt19937 rng(777);
using Row=array<unsigned,128>;
Row H,T,best;
int top;
vector<int> le[8][8];
void flip(int x,int mask){
    T[x]^=mask;
    for(int y=mask&127;y;y&=y-1)T[x^(y&-y)]^=y&-y;
}
int score(){
    int count=0;
    for(auto w:T)count+=popcount(w)+(w>>7);
    return count/2;
}
void step(int x,int slack){
    int legal[256];legal[0]=0;
    int n=1,u=0,opp=H[x]&127;
    for(int i=1;i<=128;i*=2){
        int f=0;
        for(int j=1;j<i;j*=2)if((T[x^j]&i)&&((i==128?opp:T[x^i])&j))f|=j;
        int z=n;
        for(int k=0;k<z;k++)if(!(f&legal[k])){
            int s=i|legal[k];
            legal[n++]=s;
            u=max(u,popcount((unsigned)s));
        }
    }
    int z=0;
    for(int k=0;k<n;k++)if(popcount((unsigned)legal[k])==u-slack)legal[z++]=legal[k];
    flip(x,T[x]^legal[rng()%z]);
}
void cross(){
    int parity=rng()&1,seen[128]={},a[128];fill(a,a+128,-1);
    auto go=[&](auto self,int x,int label)->bool{
        if(seen[x]==label)return false;
        seen[x]=label;
        for(int m=H[x]&T[x]&127;m;m&=m-1){
            int y=x^(m&-m);if(a[y]<0||self(self,a[y],label)){a[y]=x;return true;}
        }
        return false;
    };
    vector<int> roots,miss;
    for(int x=0;x<128;x++)if(__builtin_parity(x)==parity)roots.push_back(x);
    for(int x:roots)if(!go(go,x,x+1))miss.push_back(x);
    for(int x:miss){bool s=go(go,x,129);assert(!s);}
    for(int x=0;x<128;x++){
        bool choose=__builtin_parity(x)==parity?(seen[x]==129):(a[x]<0||seen[a[x]]!=129);
        T[x]=(T[x]&127)|128*choose;
    }
}
void print(){
    int s=score();
    if(s<=top)return;
    top=s;best=T;cout<<298+s<<" ";
    for(auto v:T)cout<<hex<<setfill('0')<<setw(2)<<v;
    cout<<dec<<endl;
}
int main(int argc,char**argv){
    auto begin=clock();string z;cin>>z>>z>>z;
    for(int i=0;i<128;i++)H[i]=stoul(z.substr(2*i,2),nullptr,16);
    for(int rd=0;rd<atoi(argv[1])&&top<385;rd++){
        T=best;
        if(rd%16==0)for(int x=0;x<128;x++)T[x]=H[x]&128;
        for(int t=0;t<8192;t++){
            int slack=rng()%8192 < unsigned((8192-t)/(1+rd%25));
            step(rng()%128,slack);
            if(t%128==127){cross();print();}
        }
    }
    cerr<<double(clock()-begin)/CLOCKS_PER_SEC<<" CPU seconds\n";
}
