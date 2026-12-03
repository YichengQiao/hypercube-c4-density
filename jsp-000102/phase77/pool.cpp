#include<bits/stdc++.h>
using namespace std;
using Row=array<unsigned char,128>;
Row H;
int t(int i){return !!(H[i]&128);}
int sign(int i,int d){return H[i]&d?-1:1;}
int mar(int i){int s=2;for(int d=1;d<128;d*=2)s+=t(i^d)*sign(i,d);return s;}
int score(){int z=0;for(int i=0;i<128;i++){z+=2*popcount(unsigned(H[i]));if (t(i)&&__builtin_parity(i))z+=mar(i)-2;}return z;}
mt19937 gen(771);
int top=-1;set<Row> printed;
void record(int old){
    int z=score();
    if(z<1366||printed.size()>=4000||!printed.insert(H).second)return;
    top=z;cout<<z<<" "<<old<<" ";for(int c:H) cout<<hex<<setw(2)<<setfill('0')<<c;cout<<dec<<endl;
}

int toggle(int i,int d){
  int w=(H[i]&d?-1:1)*(4-2*t(i)*t(i^d));
  H[i]^=d;H[i^d]^=d;return w;
}
int main(int argc,char**argv){
 ifstream file(argv[1],ios::binary);vector<Row> src;
 while (file.read((char*)H.data(),128))src.push_back(H);
 assert(!src.empty());
 for(int rd=0;rd<atoi(argv[2]);rd++){
    H=src[gen()%src.size()];
    int z=score(),old=z;record(old);
    for(int j=0;j<65536;j++){
        double temp=.06+(rd%8+2)*.15*(65536-j)/65536;
        int i=gen()&127,w;
        auto use=[&](int w){return w>=0||gen()*0x1p-32<exp(w/temp);};
        if(gen()%3==0){
           w=mar(i)*(t(i)?-1:1);
           if(!use(w))continue;
           H[i]^=128;
        }else{
           int d=1<<(gen()%7);
           if(H[i]&d)continue;
           int x[7],y[7],n=0;w=0;
           int dirs=127&H[i]&H[i^d];
           for(;dirs;dirs&=dirs-1){
              int a=dirs&-dirs;if(!(H[i^a]&d))continue;
              int q=gen()%3;
              x[n]=q==2?i^a:q==1?i^d:i;
              y[n]=q==2?d:a;
              w+=toggle(x[n],y[n]);n++;
           }
           w+=toggle(i,d);
           if(!use(w)){toggle(i,d);for(int a=0;a<n;a++)toggle(x[a],y[a]);continue;}
        }
        z+=w;if(z>=1366) {assert(score()==z);record(old);}
    }
 }
}
