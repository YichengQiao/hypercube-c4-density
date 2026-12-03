// Independently toggle physical faces in the mapped 14-slot word.
void control(string key,const int*A,const vector<int>&live){
    int deg[256]={},used[2048]={};
    unsigned char ct[16384]={};
    vector<int>fs;
    auto fid=[](int u,int k,int j){return (u&~(1<<j))+256*(8*min(j,k)+max(j,k));};
    for(int h=0;h<14;h++){
        int e=A[h],u=e/8,k=e%8;
        assert(!used[e]++ && !(u>>k&1));
        deg[u]++;deg[u^(1<<k)]++;
        for(int j=0;j<8;j++)if(j!=k){
            int f=fid(u,k,j);
            if(!ct[f]++)fs.push_back(f);
        }
    }
    vector<uint16_t> out;
    for(int f:fs)if(ct[f]&1)out.push_back(256*(f%256)+(1<<(f/2048))+(1<<(f/256%8)));
    sort(out.begin(),out.end());
    assert(out.size()==50 && string((char*)out.data(),100)==key);
    int n=0;
    for(int x=0;x<256;x++)for(int d=0;d<8;d++)if(!(x>>d&1)){
        int e=8*x+d;
        if(used[e] || deg[x]>=4 || deg[x^(1<<d)]>=4)continue;
        int b=0;for(int j=0;j<8;j++)if(j!=d)b|=ct[fid(x,d,j)];
        if(b==2){assert(n<int(live.size()) && live[n]==e);++n;}
    }
    assert(n==int(live.size()));
}
