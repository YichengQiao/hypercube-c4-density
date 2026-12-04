#include "geometry.hpp"
#include "canonical.hpp"
#include "anchors.hpp"
int main(int argc,char**argv){
    int k=atoi(argv[1]),b=atoi(argv[2]);V A(k);long tried=0,shorter=0;set<V>out;
    while(cin>>A[0]){
        for(int j=1;j<k;j++)cin>>A[j];
        for(int e=0;e<1024;e++)if(e%8!=7&&!(e>>(3+e%8)&1)){
            V H=diff(A,{e});auto h=label(H);
            if(accumulate(h.axes.begin(),h.axes.end(),0)!=2*b)continue;
            ++tried;V W=original(A,H,{}),side;
            int best=bestcut(W,0,17,&side);
            if(best<=17){shorter++;continue;}
            out.insert(Canon::canonical(diff(W,cut(side))));
        }
    }
    cout<<"single "<<tried<<" "<<shorter<<" "<<out.size()<<"\n";
    for(auto&w:out){cout<<"word";for(int e:w)cout<<" "<<e;cout<<"\n";}
}
