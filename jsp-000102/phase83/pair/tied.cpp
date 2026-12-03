// Runs before inspect. An exchange at the same address in both layers
// toggles no edge on axis 7. Retain every case whose two sizes stay 7+8.
int transferred(int(&w)[15]){
    int deg[256]={},n=0;bool sel[2048]={};
    for(int e:w){++deg[e/8];++deg[endv(e)];n+=e<1024;sel[e]=1;}
    assert(n==7||n==8);
    auto hit=[&](int l,int r){
        assert(l>=0&&r>=0);
        return l+r<15||(l+r==15&&min(l,r)<7);
    };
    for(int x=0;x<128;x++)if(deg[x]+deg[x+128]>=4){
        int l=n+7-2*deg[x],r=22-n-2*deg[x+128];
        if(hit(l,r))return 1;
        for(int i=0;i<7;i++){
             int y=x^(1<<i),e=edge(x,i);
             if(hit(l+5-2*deg[y]+4*sel[e],r+5-2*deg[y+128]+4*sel[1024+e]))return 2;
        }
    }
    return 0;
}
int main(){
    geometry();int w[15];long moves[3]={};
    while(cin>>w[0]){
        for(int j=1;j<15;j++)cin>>w[j];
        int what=transferred(w);moves[what]++;
        if(!what)inspect(w);
    }
    cerr<<moves[1]<<" "<<moves[2]<<" "<<N<<" "<<G<<" "<<signatures.size()<<"\n";
}
