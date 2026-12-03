// Direct lower-endpoint enumeration of atlas cuts; the stage-64 words are not permuted.
#include <array>
#include <set>
#include <iostream>
using namespace std;
using V=array<unsigned,8>;
int main(){
    unsigned g[6];
    set<V> negative,prisms;
    while(cin>>g[0]>>g[1]>>g[2]>>g[3]>>g[4]>>g[5]){
        bool on[64][6]{};
        for(int d=0;d<6;d++){
            int r=0;
            for(int v=0;v<64;v++)if(!(v>>d&1))on[v][d]=g[d]>>r++&1;
        }
        for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(i!=j){
            unsigned z[4][6]{};
            for(int v=0;v<64;v++)
              for(int d=0;d<6;d++)z[((v>>i)&1)+2*((v>>j)&1)][d]+=on[v][d];
            for(int s=0;s<2;s++)for(int t=0;t<2;t++){
                V out{};
                for(int q=0;q<4;q++)for(int d=0;d<6;d++)if(d!=i&&d!=j)out[q]+=z[q^(s+2*t)][d];
                out[4]=z[2*t][i];out[5]=z[2*(1-t)][i];out[6]=z[s][j];out[7]=z[1-s][j];
                negative.insert(out);
                unsigned heavy=out[4]+out[5];
                if(s==0&&(heavy==24||heavy==25)){
                    V a={16-out[4],16-out[5],out[0]+out[1],out[2]+out[3],out[6]+out[7]};
                    for(int d=0;d<6;d++)if(d!=i&&d!=j){
                        unsigned L=z[2*t][d]+z[2*t+1][d],R=z[2*(1-t)][d]+z[3-2*t][d];
                        a[5]+=L%2;a[6]+=R%2;a[7]+=(L+R)%2;
                    }
                    prisms.insert(a);
                }
            }
        }
    }
    for(auto r:negative){cout<<"N";for(auto x:r)cout<<" "<<x;cout<<"\n";}
    for(auto r:prisms){cout<<"P";for(auto x:r)cout<<" "<<x;cout<<"\n";}
}

