#define main all_pairs_main
#include "independent.cpp"
#undef main
int main(){
 int n;cin>>n;vector<vector<B>> v(n);for(auto& r:v){int s;cin>>s;r.resize(s);for(auto& b:r)for(auto& u:b)cin>>u;}
 int cnt;cin>>cnt;Checker check;
 while(cnt--){
    int i,j,ignored,t;Perm p{},inverse{};cin>>i>>j>>ignored>>t;
    for(int d=0;d<7;d++){cin>>p[d];inverse[p[d]]=d;}
    // The primary moves j into i. Move i back into j using the inverse map.
    int invshift=0;for(int d=0;d<7;d++)if(t>>d&1)invshift|=1<<inverse[d];
    array<int,64> mp{};
    for(int x=0;x<128;x++)if(popcount(unsigned(x))%2==0){
        int y=invshift;for(int d=0;d<7;d++)if(x>>d&1)y^=1<<inverse[d];mp[x&63]=y;
    }
    for(auto& a:v[i]){
        B img{},rev{};
        for(int d=0;d<7;d++)for(U w=a[d];w;w&=w-1){
            int k=inverse[d],x=mp[countr_zero(w)];
            if(popcount(unsigned(x))%2)x^=1<<k;
            img[k]|=U(1)<<(x&63);
        }
        for(int d=0;d<7;d++)rev[d]=flip(img[d],d);
        for(auto& b:v[j]){assert(check.show(img,b));assert(check.show(rev,b));}
    }
 }
 cout<<check.first<<' '<<check.second<<' '<<check.scalar<<'\n';
}
