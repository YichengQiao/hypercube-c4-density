#include<bits/stdc++.h>
using namespace std;
using W=uint64_t;
int main(int ac,char**av){
    assert(ac==3);
    ifstream src(av[1]);ofstream dst(av[2],ios::binary);
    uint64_t n=0,total[10]{};
    string line;
    while(getline(src,line)){
       const char *p=line.data(), *end=p+line.size();
       auto number=[&](){
          W x; auto c=from_chars(p,end,x); assert(c.ec==errc{}); p=c.ptr; return x;
       };
       if(number()!=n)abort(); n++;
       W q[10];
       for(int k=0;k<10;k++){
           if(p==end||*p!=' ')abort();
           p++;q[k]=number();total[k]+=q[k];
       }
       assert(p==end && q[0]==16384 && q[1]<=q[0] && q[2]<=q[1] && q[3]<=q[0]
              && q[4]<=q[3] && q[5]<=q[4] && q[7]<=q[6] && q[8]<=q[7] && q[9]<=q[8]);
       // First-pass mass is fixed. CPU and device prefilters have different strengths.
       uint32_t dstrow[7];
       int j=0;
       for(int k:{2,3,5,6,7,8,9}){assert(q[k]<=UINT32_MAX);dstrow[j++]=q[k];}
       dst.write((char*)dstrow,sizeof dstrow);
    }
    dst.close(); assert(src.eof()&&dst);
    cout<<n;for(auto x:total)cout<<" "<<x;
    cout<<"\n";
}
