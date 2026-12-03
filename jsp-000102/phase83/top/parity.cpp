// After the first exclusion, a new class requires every minimizing
// direction to have a minority side with exactly ten defects.
#include "../../phase82/radius/symmetry.hpp"
int main(){
    geometry(); int a[15],p[16384]={};
    while(cin>>a[0]){
        for(int i=1;i<15;i++)cin>>a[i];
        for(int e:a)for(int f:squares[e])p[f]^=1;
        int count[8][2]={},z=0;
        for(int e:a)for(int f:squares[e])if(p[f]){
            p[f]=0;z++;
            for(int d=0;d<8;d++)if(d!=f/2048 && d!=(f/256%8))
                ++count[d][(f>>d)&1];
        }
        assert(z==55);
        bool exists=false,ok=true;
        for(auto& row:count){
            int s=row[0]+row[1];assert(s<=44);
            if(s==44){exists=true;ok&=min(row[0],row[1])==10;}
        }
        assert(exists);cout<<ok<<'\n';
    }
}
