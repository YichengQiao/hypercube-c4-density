// Appended to the parity-class filter in the build step.
int main(int argc,char**argv){
    geometry();
    int z=atoi(argv[1]),m=atoi(argv[2]),need=atoi(argv[3]),n=15-z-m;
    Shape B(m),pool;
    for(int e:all_edges)if(endv(e)<128)pool.push_back(e);
    long attempts=0,candidates=0;
    while(cin>>B[0]){
        for(int j=1;j<m;j++)cin>>B[j];
        bool base[16384]={};int h=0;
        for(int e:B)for(int f:squares[e])if(f/256%8!=7)h+=2*(base[f]^=1)-1;
        if(h+need!=52)continue;
        int w[15],deg[128]={};bool present[1024]={};
        int mask[128]={};
        for(int j=0;j<m;j++){
            int e=B[j];present[e]=true;w[j]=e+1024;
            for(int v:{e/8,endv(e)}){++deg[v];mask[v]|=1<<(e%8);}
        }
        Shape eligible;
        for(int x=0;x<128;x++)if(deg[x]<=2 && (z==1 ? deg[x]+n>=8 :
            z==2 ? deg[x]+n>=8 : deg[x]==2))eligible.push_back(x);
        auto one=[&](const Shape&sites){
            bool marked[128]={},H[1024]={};int internal=0,k=n-5-3*z;
            for(int j=0;j<z;j++){w[m+j]=8*sites[j]+7;marked[sites[j]]=true;}
            Shape in;
            for(int e:B){
                if(marked[e/8]!=marked[endv(e)])k++;
                else in.push_back(e);
            }
            for(int x:sites)for(int j=0;j<7;j++){
                int e=edge(x,j),y=x^(1<<j);
                if(marked[y])internal+=x<y;
                else if(!present[e])in.push_back(e);
            }
            if(internal!=z-1)return;
            k+=internal;
            if(k<0)return;
            assert(k<=2 && int(in.size())==5+n-2*k);
            for(int e:in)H[e]=true;
            int cnt[128]={};
            unsigned char odd[16384]={};
            auto flip=[&](int e){
                int d=0;
                for(int f:squares[e])if(f/256%8!=7)d+=2*(odd[f]^=1)-1;
                return d;
            };
            auto rec=[&](auto&&self,int i,int pos,int a,int hits)->void{
                if(abs(a-need)>6*(n-i))return;
                if(hits+n-i<5+3*z-internal-m)return; // k of reversed pair ≥0
                if(i==n){
                    ++attempts;
                    // copying at every axis is a valid 15-step lower bound.
                    int D[8]={},sz[8][2]={};bool q[16384]={};
                    for(int e:w){
                        for(int f:squares[e]){
                            int s=(q[f]^=1)?1:-1;D[f/2048]+=s;D[f/256%8]+=s;
                        }
                        for(int d=0;d<8;d++)if(e%8!=d)sz[d][(e/8)>>d&1]++;
                    }
                    assert(accumulate(D,D+8,0)==114 && D[7]==5);
                    for(int d=0;d<7;d++)if(D[d]<5||2*min(sz[d][0],sz[d][1])+D[d]<15)return;
                    ++candidates;inspect(w);return;
                }
                auto add=[&](int e,int j){
                    int x=e/8,y=endv(e);
                    if(cnt[x]>=(marked[x]?2:n==6?3:4)||cnt[y]>=(marked[y]?2:n==6?3:4))return;
                    int plus=marked[x]!=marked[y];
                    if(hits+plus+n-i-1<5+3*z-internal-m)return;
                    ++cnt[x];++cnt[y];w[m+z+i]=e;
                    int step=flip(e);
                    self(self,i+1,j,a+step,hits+plus);
                    flip(e);--cnt[x];--cnt[y];
                };
                if(i<n-k){
                    for(int j=pos;j<=int(in.size())-(n-k-i);j++)add(in[j],i+1==n-k?0:j+1);
                }else{
                    for(int j=pos;j<=int(pool.size())-(n-i);j++)if(!H[pool[j]])add(pool[j],j+1);
                }
            };
            rec(rec,0,0,0,0);
        };
        if(z==1)for(int s:eligible)one({s});
        if(z==2)for(int s:eligible)for(int t:eligible)if(t>s&&pc(s^t)==1)one({s,t});
        if(z==3)for(int s:eligible)for(int t:eligible)if(t>s)for(int r:eligible)if(r>t)one({s,t,r});
    }
    cerr<<attempts<<" "<<candidates<<" "<<N<<" "<<G<<" "<<signatures.size()<<endl;
}
