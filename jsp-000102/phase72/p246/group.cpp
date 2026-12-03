#include<bits/stdc++.h>
using namespace std;
using W=uint64_t;
int main(){
  W h;
  while(cin>>h){
    W best=~W(0);int flip=0;array<int,6>order;
    for(W v=h;v;v&=v-1){
        int x=countr_zero(v);array<unsigned,6>color{};
        for(W u=h;u;u&=u-1){
            auto d=unsigned(x^countr_zero(u));
            for(auto b=d;b;b&=b-1)color[countr_zero(b)]+=1u<<(4*popcount(d));
        }
        array<int,6>p={0,1,2,3,4,5};
        stable_sort(p.begin(),p.end(),[&](int a,int b){return color[a]<color[b];});
        int run[6],r=0;
        for(int i=0;i<6;i++){
            if(i&&color[p[i]]!=color[p[i-1]])r=i;
            run[i]=r;
        }
        while(true){
            W y=0;
            for(W u=h;u;u&=u-1){
                int a=countr_zero(u)^x,z=0;
                for(int i=0;i<6;i++)z+=(a>>p[i]&1)<<i;
                y|=W(1)<<z;
            }
            if(y<best)best=y,flip=x,order=p;
            int i=5;
            while(i>=0&&!next_permutation(p.begin()+run[i],p.begin()+i+1))i=run[i]-1;
            if(i<0)break;
        }
    }
    cout<<best<<" "<<flip<<" ";for(int q:order)cout<<q;cout<<'\n';
  }
}
