// All directional counts after splitting local direction 0.
// Translations can only exchange the two sides, never change their counts.
int main(){
 V p{0,1,2,3,4};
 do{for(int k=0;k<32;k++)ops.emplace_back(p,k);}while(next_permutation(p.begin(),p.end()-1));
 map<V,set<array<int,4>>> ans;
 for(gap=0;gap<=2;gap++){
    small.clear();seen.clear();
    for(U h=1;h<65536;h++)if(popcount(h)>=2&&popcount(h)<=4)lessChart(h);
    // Store types before permuting to avoid repeated insertion.
    set<array<int,9>> types;
    for(auto &g:small)for(int i=0;i<4;i++){
        array<int,9> a{};a[0]=popcount(g[i]);int n=0;
        int mask[4]={21845,13107,3855,255};
        for(int j=0;j<5;j++)if(i!=j){
            n++;a[n]=popcount(g[j]);a[n+4]=popcount(U(g[j]&mask[i-(j<i)]));
        }
        types.insert(a);
    }
    for(auto &a:types){
       array<int,4>q{1,2,3,4};
       do{
          V v={a[0]};array<int,4>x,y;
          for(int j=0;j<4;j++){
             v[j+1]=a[q[j]];x[j]=a[q[j]+4];y[j]=v[j+1]-x[j];
          }
          ans[v].insert(x);ans[v].insert(y);
       }while(next_permutation(q.begin(),q.end()-1));
    }
 }
 for(auto &[q,r]:ans)for(auto &u:r){
    for(int k:q)cout<<k<<" ";for(int k:u)cout<<k<<" ";cout<<"\n";
 }
}
