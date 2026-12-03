#include<bits/stdc++.h>
using namespace std;
using Row=array<unsigned char,128>;
Row H;
int t(int i){return !!(H[i]&128);}
int sign(int i,int d){return H[i]&d?-1:1;}
int mar(int i){int s=2;for(int d=1;d<128;d*=2)s+=t(i^d)*sign(i,d);return s;}
int score(){int z=0;for(int i=0;i<128;i++){z+=2*popcount(unsigned(H[i]));if (t(i)&&__builtin_parity(i))z+=mar(i)-2;}return z;}
mt19937 gen(771);
int top=-1;
void record(int old){
    int z=score();
    if(z<=top)return;
    top=z;cout<<z<<" "<<old<<" ";for(int c:H) cout<<hex<<setw(2)<<setfill('0')<<c;cout<<dec<<endl;
}
int main(int argc,char**argv){
    ifstream file(argv[1],ios::binary);vector<Row> source;
    while (file.read((char*)H.data(),128))source.push_back(H);
    assert(!source.empty());
    int runs=atoi(argv[2]);
    for(int rd=0;rd<runs;rd++){
        H=source[gen()%source.size()];
        int old=score();record(old);
        int side=rd%2,V[64],k=0,M[128];
        for(int i=0;i<128;i++){
            if(__builtin_parity(i)==side){V[k++]=i;continue;}
            M[i]=mar(i);
            if((M[i]>0)!=t(i))H[i]^=128;
        }
        int best=score();record(old);
        for(int j=0;j<16384;j++){
            int i=V[gen()&63],s=1-2*t(i),w=2*s;
            for(int d=1;d<128;d*=2){
                int a=M[i^d];
                w+=max(0,a+s*sign(i,d))-max(0,a);
            }
            if(w<0 && gen()*0x1p-32>exp(w/(0.06+0.75*(16384-j)/16384)))continue;
            H[i]^=128;
            for(int d=1;d<128;d*=2){
                int v=i^d;M[v]+=s*sign(i,d);
                if((M[v]>0)!=t(v))H[v]^=128;
            }
            best+=w;if(best>top){assert(best==score());record(old);}
        }
    }
}
